import OMAReductions.R_oeis_a059958_R1
import Mathlib

namespace A059958H1

open OMA.S_oeis_a059958

/-! ### Counting distinct prime factors in the kernel -/

/-- Trial division, exact below `729 = 27 ^ 2`. -/
def isP (x : ℕ) : Bool :=
  decide (2 ≤ x) && (List.range 27).all (fun d => d < 2 || x < d * d || x % d != 0)

theorem isP_iff {x : ℕ} (hx : x < 729) : isP x = true ↔ x.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra np
    have hm := Nat.minFac_sq_le_self (by omega) np
    have hpm := Nat.minFac_prime (show x ≠ 1 by omega)
    have h2m := hpm.two_le
    have hlt : x.minFac < 27 := by nlinarith
    rcases h _ hlt with (h' | h') | h'
    · omega
    · rw [pow_two] at hm; omega
    · exact absurd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x)) h'
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases hd : d < 2
    · simp [hd]
    by_cases hdd : x < d * d
    · simp [hdd]
    right
    intro hm
    have hdv : d ∣ x := Nat.dvd_of_mod_eq_zero hm
    rcases hp.eq_one_or_self_of_dvd d hdv with h | h
    · omega
    · subst h; nlinarith

/-- `cntD x k` counts the primes below `k` that divide `x`. -/
def cntD (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cntD x k + if (x % k == 0 && isP k) = true then 1 else 0

theorem count_eq (x : ℕ) : ∀ k, k ≤ 729 → Nat.count (fun p => p.Prime ∧ p ∣ x) k = cntD x k
  | 0, _ => by simp [cntD]
  | k + 1, h => by
    rw [Nat.count_succ, count_eq x k (by omega), cntD]
    congr 1
    have key : ((x % k == 0 && isP k) = true) ↔ (k.Prime ∧ k ∣ x) := by
      rw [Bool.and_eq_true, beq_iff_eq, isP_iff (by omega), Nat.dvd_iff_mod_eq_zero]
      exact and_comm
    by_cases hp : k.Prime ∧ k ∣ x
    · rw [if_pos hp, if_pos (key.mpr hp)]
    · rw [if_neg hp, if_neg (fun h' => hp (key.mp h'))]

/-- The number of distinct prime factors, by counting. -/
def om (x : ℕ) : ℕ := cntD x (x + 1)

theorem card_eq {x : ℕ} (hx : x < 728) : x.primeFactors.card = om x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp only [Nat.primeFactors_zero, Finset.card_empty]
    decide
  · rw [om, ← count_eq x (x + 1) (by omega), Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp, hd, _⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hx0 hd), hp, hd⟩
    · rintro ⟨_, hp, hd⟩
      exact ⟨hp, hd, by omega⟩

theorem card_mul {m : ℕ} (hm : m < 727) :
    (m * (m + 1)).primeFactors.card = om m + om (m + 1) := by
  have hc : Nat.Coprime m (m + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
  rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors,
    card_eq (x := m) (by omega), card_eq (x := m + 1) (by omega)]

/-! ### Checking a range -/

def rng (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k + 1 => f lo && rng f (lo + 1) k

theorem rng_sound (f : ℕ → Bool) :
    ∀ k lo, rng f lo k = true → ∀ n, lo ≤ n → n < lo + k → f n = true
  | 0, _, _, n, h1, h2 => by omega
  | k + 1, lo, h, n, h1, h2 => by
    simp only [rng, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact rng_sound f k (lo + 1) h.2 n h1 (by omega)

/-- `m * (m + 1)` has fewer than `n` distinct prime factors. -/
def below (n m : ℕ) : Bool := decide (om m + om (m + 1) < n)

theorem rng_join (f : ℕ → Bool) : ∀ a lo b, rng f lo a = true → rng f (lo + a) b = true →
    rng f lo (a + b) = true
  | 0, lo, b, _, h => by simpa using h
  | a + 1, lo, b, h1, h2 => by
    simp only [rng, Bool.and_eq_true] at h1
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [rng, Bool.and_eq_true]
    exact ⟨h1.1, rng_join f a (lo + 1) b h1.2 (by rw [show lo + 1 + a = lo + (a + 1) by omega]; exact h2)⟩

/-- The value `v` of row `n`: `v * (v + 1)` has exactly `n` distinct prime factors. -/
def ok (n v : ℕ) : Bool :=
  decide (1 ≤ v) && decide (v < 726) && (om v + om (v + 1) == n)

theorem sInf_eq_of {S : Set ℕ} {v : ℕ} (h1 : v ∈ S) (h2 : ∀ m < v, m ∉ S) : sInf S = v := by
  apply le_antisymm (Nat.sInf_le h1)
  by_contra h
  exact h2 _ (Nat.lt_of_not_le h) (Nat.sInf_mem ⟨v, h1⟩)

theorem row {n v : ℕ} (h : ok n v = true) (hr : rng (below n) 1 (v - 1) = true) :
    a n = base n - 1 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, hv⟩, hat⟩ := h
  have hlo : ∀ m, 1 ≤ m → m < v → om m + om (m + 1) < n := by
    intro m hm1 hm2
    have := rng_sound (below n) (v - 1) 1 hr m hm1 (by omega)
    simpa [below] using this
  have ha : a n = v := by
    unfold a
    apply sInf_eq_of
    · exact ⟨h1, by rw [card_mul (m := v) (by omega), hat]⟩
    · rintro m hm ⟨hm1, hmn⟩
      rw [card_mul (m := m) (by omega)] at hmn
      have := hlo m hm1 hm
      omega
  have hb : base n = v + 1 := by
    unfold base
    apply sInf_eq_of
    · refine ⟨by omega, ?_⟩
      rw [card_eq (x := v + 1) (by omega), Nat.add_sub_cancel, card_eq (x := v) (by omega),
        add_comm, hat]
    · rintro b hb ⟨hb2, hbn⟩
      rw [card_eq (x := b) (by omega), card_eq (x := b - 1) (by omega)] at hbn
      have := hlo (b - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      omega
  rw [ha, hb, Nat.add_sub_cancel]

def c1 : PLift (ok 1 1 = true ∧ rng (below 1) 1 0 = true) := ⟨by decide +kernel⟩
def c2 : PLift (ok 2 2 = true ∧ rng (below 2) 1 1 = true) := ⟨by decide +kernel⟩
def c3 : PLift (ok 3 5 = true ∧ rng (below 3) 1 4 = true) := ⟨by decide +kernel⟩
def c4 : PLift (ok 4 14 = true ∧ rng (below 4) 1 13 = true) := ⟨by decide +kernel⟩
def c5 : PLift (ok 5 65 = true ∧ rng (below 5) 1 64 = true) := ⟨by decide +kernel⟩
def c6 : PLift (ok 6 209 = true) := ⟨by decide +kernel⟩
def c7 : PLift (ok 7 714 = true) := ⟨by decide +kernel⟩
def c6_0 : PLift (rng (below 6) 1 50 = true) := ⟨by decide +kernel⟩
def c6_1 : PLift (rng (below 6) 51 50 = true) := ⟨by decide +kernel⟩
def c6_2 : PLift (rng (below 6) 101 50 = true) := ⟨by decide +kernel⟩
def c6_3 : PLift (rng (below 6) 151 50 = true) := ⟨by decide +kernel⟩
def c6_4 : PLift (rng (below 6) 201 8 = true) := ⟨by decide +kernel⟩

theorem r6 : rng (below 6) 1 208 = true :=
  (rng_join _ 200 1 8
    (rng_join _ 150 1 50
    (rng_join _ 100 1 50
    (rng_join _ 50 1 50
    c6_0.down c6_1.down) c6_2.down) c6_3.down) c6_4.down)

def c7_0 : PLift (rng (below 7) 1 50 = true) := ⟨by decide +kernel⟩
def c7_1 : PLift (rng (below 7) 51 50 = true) := ⟨by decide +kernel⟩
def c7_2 : PLift (rng (below 7) 101 50 = true) := ⟨by decide +kernel⟩
def c7_3 : PLift (rng (below 7) 151 50 = true) := ⟨by decide +kernel⟩
def c7_4 : PLift (rng (below 7) 201 50 = true) := ⟨by decide +kernel⟩
def c7_5 : PLift (rng (below 7) 251 50 = true) := ⟨by decide +kernel⟩
def c7_6 : PLift (rng (below 7) 301 50 = true) := ⟨by decide +kernel⟩
def c7_7 : PLift (rng (below 7) 351 50 = true) := ⟨by decide +kernel⟩
def c7_8 : PLift (rng (below 7) 401 50 = true) := ⟨by decide +kernel⟩
def c7_9 : PLift (rng (below 7) 451 50 = true) := ⟨by decide +kernel⟩
def c7_10 : PLift (rng (below 7) 501 50 = true) := ⟨by decide +kernel⟩
def c7_11 : PLift (rng (below 7) 551 50 = true) := ⟨by decide +kernel⟩
def c7_12 : PLift (rng (below 7) 601 50 = true) := ⟨by decide +kernel⟩
def c7_13 : PLift (rng (below 7) 651 50 = true) := ⟨by decide +kernel⟩
def c7_14 : PLift (rng (below 7) 701 13 = true) := ⟨by decide +kernel⟩

theorem r7 : rng (below 7) 1 713 = true :=
  (rng_join _ 700 1 13
    (rng_join _ 650 1 50
    (rng_join _ 600 1 50
    (rng_join _ 550 1 50
    (rng_join _ 500 1 50
    (rng_join _ 450 1 50
    (rng_join _ 400 1 50
    (rng_join _ 350 1 50
    (rng_join _ 300 1 50
    (rng_join _ 250 1 50
    (rng_join _ 200 1 50
    (rng_join _ 150 1 50
    (rng_join _ 100 1 50
    (rng_join _ 50 1 50
    c7_0.down c7_1.down) c7_2.down) c7_3.down) c7_4.down) c7_5.down) c7_6.down) c7_7.down) c7_8.down) c7_9.down) c7_10.down) c7_11.down) c7_12.down) c7_13.down) c7_14.down)

end A059958H1

theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  intro n hn h7
  interval_cases n
  · exact A059958H1.row A059958H1.c1.down.1 A059958H1.c1.down.2
  · exact A059958H1.row A059958H1.c2.down.1 A059958H1.c2.down.2
  · exact A059958H1.row A059958H1.c3.down.1 A059958H1.c3.down.2
  · exact A059958H1.row A059958H1.c4.down.1 A059958H1.c4.down.2
  · exact A059958H1.row A059958H1.c5.down.1 A059958H1.c5.down.2
  · exact A059958H1.row A059958H1.c6.down A059958H1.r6
  · exact A059958H1.row A059958H1.c7.down A059958H1.r7
