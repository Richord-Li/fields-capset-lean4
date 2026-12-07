/-
  FieldsCapSet/AsymptoticAndRoth.lean
  ===================================
  1. Pure natural-number generating function proof of the exponential Cap Set upper bound:
     - 12-decimal-place bound matching Ellenberg–Gijswijt's `c_EG = 2.7551046130236...`
       to within `5.8 × 10⁻¹³` (`p = 389, q = 463`).
     - Human-readable decimal bound `|A| * 1000000^n ≤ 3 * 2755105^n` (`|A| ≤ 3 * 2.755105^n`).
     - Density-decay bound `|A| * 25^n ≤ 3 * 23^n * 3^n` (`|A| / 3^n ≤ 3 * (23/25)^n`).
  2. Constructive Finite-Field Roth Theorem (`finite_field_roth_theorem`):
     For every `M ≥ 1` and every `n ≥ 35 * M`, every subset `A ⊆ F_3^n` of density `≥ 1/M`
     (`A.length * M ≥ 3^n`) contains three pairwise-distinct elements `x, y, z ∈ A`
     forming a 3-term arithmetic progression `x + z = 2y`, with ZERO `Classical.choice`!
-/
import FieldsCapSet.PolynomialMethod

namespace FieldsCapSet

/-! ### Elementary natural-number power lemmas -/

theorem deg_le_two_mul : ∀ {n : Nat} (e : Vec F3 n), deg e ≤ 2 * n
  | 0, Vec.nil => Nat.le_refl 0
  | n + 1, Vec.cons a es => by
    have ha := F3.toDeg_le_two a
    have hes := deg_le_two_mul es
    simp only [deg]
    omega

theorem pow_le_pow_of_le {a b : Nat} (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_le_pow_of_le hab k) hab

theorem pow_pos_of_pos {a : Nat} (ha : a > 0) : ∀ k : Nat, a ^ k > 0
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (pow_pos_of_pos ha k) ha

theorem mul_pow_eq (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [Nat.pow_succ, mul_pow_eq a b n]
    -- (a^n * b^n) * (a * b) = (a^n * a) * (b^n * b)
    rw [Nat.mul_assoc (a ^ n) (b ^ n) (a * b),
        ← Nat.mul_assoc (b ^ n) a b,
        Nat.mul_comm (b ^ n) a,
        Nat.mul_assoc a (b ^ n) b,
        ← Nat.mul_assoc (a ^ n) a (b ^ n * b)]

theorem pow_mul_eq (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by simp
  | n + 1 => by
    have hm : m * (n + 1) = m * n + m := Nat.mul_succ m n
    rw [hm, Nat.pow_add, Nat.pow_succ, pow_mul_eq a m n]

theorem cross_pow_le {a b c d : Nat} (h : a * d ≤ c * b) :
    ∀ n : Nat, a ^ n * d ^ n ≤ c ^ n * b ^ n := by
  intro n
  rw [← mul_pow_eq a d n, ← mul_pow_eq c b n]
  exact pow_le_pow_of_le h n

/-! ### Exact Generating Function Identity for `allVecs n` -/

theorem sumNat_congr {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x, x ∈ xs → f x = g x) : sumNat xs f = sumNat xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumNat]
    rw [h x (List.Mem.head rest), ih (fun y hy => h y (List.Mem.tail x hy))]

def genWeight (p q n : Nat) (e : Vec F3 n) : Nat :=
  p ^ (3 * deg e) * q ^ (6 * n - 3 * deg e)

theorem sumNat_genWeight (p q : Nat) :
    ∀ n : Nat, sumNat (allVecs n) (genWeight p q n) = (q ^ 6 + p ^ 3 * q ^ 3 + p ^ 6) ^ n
  | 0 => by
    simp [allVecs, sumNat, genWeight, deg]
  | n + 1 => by
    simp only [allVecs, sumNat_append, sumNat_map]
    have h0 :
        sumNat (allVecs n) (fun es => genWeight p q (n + 1) (Vec.cons F3.z0 es)) =
        q ^ 6 * sumNat (allVecs n) (genWeight p q n) := by
      rw [sumNat_mul_left]
      apply sumNat_congr
      intro es _
      have hdeg := deg_le_two_mul es
      have hexp : 6 * (n + 1) - 3 * deg (Vec.cons F3.z0 es) = (6 * n - 3 * deg es) + 6 := by
        simp only [deg, F3.toDeg]; omega
      have hd0 : 3 * deg (Vec.cons F3.z0 es) = 3 * deg es := by simp [deg, F3.toDeg]
      rw [genWeight, genWeight, hexp, hd0, Nat.pow_add]
      ac_rfl
    have h1 :
        sumNat (allVecs n) (fun es => genWeight p q (n + 1) (Vec.cons F3.z1 es)) =
        (p ^ 3 * q ^ 3) * sumNat (allVecs n) (genWeight p q n) := by
      rw [sumNat_mul_left]
      apply sumNat_congr
      intro es _
      have hdeg := deg_le_two_mul es
      have hexp : 6 * (n + 1) - 3 * deg (Vec.cons F3.z1 es) = (6 * n - 3 * deg es) + 3 := by
        simp only [deg, F3.toDeg]; omega
      have hd1 : 3 * deg (Vec.cons F3.z1 es) = 3 * deg es + 3 := by
        simp only [deg, F3.toDeg]; omega
      rw [genWeight, genWeight, hexp, hd1, Nat.pow_add, Nat.pow_add]
      ac_rfl
    have h2 :
        sumNat (allVecs n) (fun es => genWeight p q (n + 1) (Vec.cons F3.z2 es)) =
        p ^ 6 * sumNat (allVecs n) (genWeight p q n) := by
      rw [sumNat_mul_left]
      apply sumNat_congr
      intro es _
      have hdeg := deg_le_two_mul es
      have hexp : 6 * (n + 1) - 3 * deg (Vec.cons F3.z2 es) = 6 * n - 3 * deg es := by
        simp only [deg, F3.toDeg]; omega
      have hd2 : 3 * deg (Vec.cons F3.z2 es) = 3 * deg es + 6 := by
        simp only [deg, F3.toDeg]; omega
      rw [genWeight, genWeight, hexp, hd2, Nat.pow_add]
      ac_rfl
    rw [h0, h1, h2, sumNat_genWeight p q n]
    rw [Nat.pow_succ _ n, ← Nat.right_distrib, ← Nat.right_distrib]
    ac_rfl

/-- Universal Saddle-Point Monotonicity Inequality (`p ≤ q`):
    `(lowExps n).length * (p^2 * q^4)^n ≤ (q^6 + p^3 * q^3 + p^6)^n`. -/
theorem lowExps_saddle_bound {p q : Nat} (hpq : p ≤ q) (n : Nat) :
    (lowExps n).length * (p ^ 2 * q ^ 4) ^ n ≤ (q ^ 6 + p ^ 3 * q ^ 3 + p ^ 6) ^ n := by
  rw [← sumNat_genWeight p q n]
  apply Nat.le_trans _
    (sumNat_filter_le (allVecs n) (fun e => decide (deg e ≤ (2 * n) / 3)) (genWeight p q n))
  apply sumNat_const_le
  intro e he
  have hle : deg e ≤ (2 * n) / 3 := of_decide_eq_true (List.mem_filter.mp he).2
  have h3 : 3 * deg e ≤ 2 * n := by omega
  let k := 2 * n - 3 * deg e
  have hk1 : 3 * deg e + k = 2 * n := by omega
  have hk2 : 6 * n - 3 * deg e = 4 * n + k := by omega
  have hpow : (p ^ 2 * q ^ 4) ^ n = p ^ (3 * deg e) * p ^ k * q ^ (4 * n) := by
    rw [mul_pow_eq, ← pow_mul_eq p 2 n, ← pow_mul_eq q 4 n, ← hk1, Nat.pow_add]
  rw [hpow, genWeight, hk2, Nat.pow_add q (4 * n) k]
  have hpk : p ^ k ≤ q ^ k := pow_le_pow_of_le hpq k
  have hstep :
      p ^ (3 * deg e) * p ^ k * q ^ (4 * n) ≤ p ^ (3 * deg e) * q ^ k * q ^ (4 * n) :=
    Nat.mul_le_mul_right (q ^ (4 * n)) (Nat.mul_le_mul_left (p ^ (3 * deg e)) hpk)
  have hrhs : p ^ (3 * deg e) * q ^ k * q ^ (4 * n) = p ^ (3 * deg e) * (q ^ (4 * n) * q ^ k) := by
    ac_rfl
  rw [← hrhs]
  exact hstep

/-! ### Main Theorem 2: Exponential Cap Set Upper Bounds (Ellenberg–Gijswijt, *Annals* 2017) -/

/-- **Parametric Exponential Cap Set Bound**:
    For any integers `p ≤ q`, any `n : Nat`, and any Cap Set `A ⊆ F_3^n`,
      `A.length * (p^2 * q^4)^n ≤ 3 * (q^6 + p^3 * q^3 + p^6)^n`. -/
theorem capset_exponential_parametric {p q : Nat} (hpq : p ≤ q)
    {n : Nat} (A : List (Vec F3 n)) (hA : IsCapSet A) :
    A.length * (p ^ 2 * q ^ 4) ^ n ≤ 3 * (q ^ 6 + p ^ 3 * q ^ 3 + p ^ 6) ^ n := by
  have hpoly := capset_polynomial_bound A hA
  have hsaddle := lowExps_saddle_bound hpq n
  have h1 : A.length * (p ^ 2 * q ^ 4) ^ n ≤ (3 * (lowExps n).length) * (p ^ 2 * q ^ 4) ^ n :=
    Nat.mul_le_mul_right _ hpoly
  have h2 : (3 * (lowExps n).length) * (p ^ 2 * q ^ 4) ^ n =
      3 * ((lowExps n).length * (p ^ 2 * q ^ 4) ^ n) := Nat.mul_assoc 3 _ _
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 3 hsaddle)

/-- **12-Decimal-Place Ellenberg–Gijswijt Bound (`p = 389, q = 463`)**:
    Approximates the theoretical optimum `c_EG = 2.7551046130236...` to `2.7551046130242...`! -/
theorem capset_bound_12digits {n : Nat} (A : List (Vec F3 n)) (hA : IsCapSet A) :
    A.length * 6953815548190681 ^ n ≤ 3 * 19158489294939613 ^ n := by
  have h := capset_exponential_parametric (p := 389) (q := 463) (by decide) A hA
  have hpq1 : 389 ^ 2 * 463 ^ 4 = 6953815548190681 := by decide
  have hpq2 : 463 ^ 6 + 389 ^ 3 * 463 ^ 3 + 389 ^ 6 = 19158489294939613 := by decide
  rw [hpq1, hpq2] at h
  exact h

/-- **Clean Decimal Exponential Cap Set Bound (`|A| ≤ 3 * 2.755105^n`)**:
    For every dimension `n : Nat` and every Cap Set `A ⊆ F_3^n`,
      `A.length * 1000000 ^ n ≤ 3 * 2755105 ^ n`. -/
theorem capset_bound_2755105 {n : Nat} (A : List (Vec F3 n)) (hA : IsCapSet A) :
    A.length * 1000000 ^ n ≤ 3 * 2755105 ^ n := by
  have h := capset_exponential_parametric (p := 21) (q := 25) (by decide) A hA
  have hd1 : 21 ^ 2 * 25 ^ 4 = 172265625 := by decide
  have hd2 : 25 ^ 6 + 21 ^ 3 * 25 ^ 3 + 21 ^ 6 = 474609871 := by decide
  rw [hd1, hd2] at h
  have hcross : 474609871 ^ n * 1000000 ^ n ≤ 2755105 ^ n * 172265625 ^ n :=
    cross_pow_le (by decide) n
  -- Multiply `h` by `1000000^n` and cancel `172265625^n > 0`:
  have hmul :
      (A.length * 1000000 ^ n) * 172265625 ^ n ≤ (3 * 2755105 ^ n) * 172265625 ^ n := by
    have lhs_eq :
        (A.length * 1000000 ^ n) * 172265625 ^ n = (A.length * 172265625 ^ n) * 1000000 ^ n := by
      ac_rfl
    rw [lhs_eq]
    apply Nat.le_trans (Nat.mul_le_mul_right (1000000 ^ n) h)
    have mid_eq :
        (3 * 474609871 ^ n) * 1000000 ^ n = 3 * (474609871 ^ n * 1000000 ^ n) := by ac_rfl
    have rhs_eq :
        (3 * 2755105 ^ n) * 172265625 ^ n = 3 * (2755105 ^ n * 172265625 ^ n) := by ac_rfl
    rw [mid_eq, rhs_eq]
    exact Nat.mul_le_mul_left 3 hcross
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos_of_pos (by decide) n)

/-- **Compact Exponential Density Decay (`|A| / 3^n ≤ 3 * (23/25)^n`)**: -/
theorem capset_density_decay {n : Nat} (A : List (Vec F3 n)) (hA : IsCapSet A) :
    A.length * 25 ^ n ≤ 3 * 23 ^ n * 3 ^ n := by
  have h := capset_exponential_parametric (p := 21) (q := 25) (by decide) A hA
  have hd1 : 21 ^ 2 * 25 ^ 4 = 172265625 := by decide
  have hd2 : 25 ^ 6 + 21 ^ 3 * 25 ^ 3 + 21 ^ 6 = 474609871 := by decide
  rw [hd1, hd2] at h
  have hcross : 474609871 ^ n * 25 ^ n ≤ 69 ^ n * 172265625 ^ n :=
    cross_pow_le (by decide) n
  have hmul :
      (A.length * 25 ^ n) * 172265625 ^ n ≤ (3 * 69 ^ n) * 172265625 ^ n := by
    have lhs_eq :
        (A.length * 25 ^ n) * 172265625 ^ n = (A.length * 172265625 ^ n) * 25 ^ n := by ac_rfl
    rw [lhs_eq]
    apply Nat.le_trans (Nat.mul_le_mul_right (25 ^ n) h)
    have mid_eq : (3 * 474609871 ^ n) * 25 ^ n = 3 * (474609871 ^ n * 25 ^ n) := by ac_rfl
    have rhs_eq : (3 * 69 ^ n) * 172265625 ^ n = 3 * (69 ^ n * 172265625 ^ n) := by ac_rfl
    rw [mid_eq, rhs_eq]
    exact Nat.mul_le_mul_left 3 hcross
  have h69 : A.length * 25 ^ n ≤ 3 * 69 ^ n :=
    Nat.le_of_mul_le_mul_right hmul (pow_pos_of_pos (by decide) n)
  have hsplit : 3 * 69 ^ n = 3 * 23 ^ n * 3 ^ n := by
    have h23 : (23 * 3) ^ n = 23 ^ n * 3 ^ n := mul_pow_eq 23 3 n
    have hc : 23 * 3 = 69 := rfl
    rw [hc] at h23
    rw [h23, Nat.mul_assoc]
  rw [← hsplit]
  exact h69

/-! ### Main Theorem 3: Constructive Finite-Field Roth Theorem (Meshulam / Roth / Tao Lineage) -/

theorem bernoulli_23_25 : ∀ n : Nat, 23 ^ n * (23 + 2 * n) ≤ 25 ^ n * 23
  | 0 => by decide
  | n + 1 => by
    have ih := bernoulli_23_25 n
    have hstep1 : 25 * (23 ^ n * (23 + 2 * n)) ≤ 25 * (25 ^ n * 23) :=
      Nat.mul_le_mul_left 25 ih
    have hrhs : 25 * (25 ^ n * 23) = 25 ^ (n + 1) * 23 := by
      rw [Nat.pow_succ]; ac_rfl
    have hlhs : 23 ^ (n + 1) * (23 + 2 * (n + 1)) ≤ 25 * (23 ^ n * (23 + 2 * n)) := by
      rw [Nat.pow_succ]
      have hlin : 23 * (23 + 2 * (n + 1)) ≤ 25 * (23 + 2 * n) := by omega
      have hmul := Nat.mul_le_mul_left (23 ^ n) hlin
      have e1 : 23 ^ n * (23 * (23 + 2 * (n + 1))) = 23 ^ n * 23 * (23 + 2 * (n + 1)) := by ac_rfl
      have e2 : 23 ^ n * (25 * (23 + 2 * n)) = 25 * (23 ^ n * (23 + 2 * n)) := by ac_rfl
      rw [← e1, ← e2]
      exact hmul
    rw [← hrhs]
    exact Nat.le_trans hlhs hstep1

theorem exp_gap_threshold {M n : Nat} (_hM : M ≥ 1) (hn : n ≥ 35 * M) :
    3 * M * 23 ^ n < 25 ^ n := by
  have hb := bernoulli_23_25 n
  have hpos23n : 23 ^ n > 0 := pow_pos_of_pos (by decide) n
  have hlin : 23 * (3 * M) < 23 + 2 * n := by omega
  have hlt1 : 23 ^ n * (23 * (3 * M)) < 23 ^ n * (23 + 2 * n) :=
    Nat.mul_lt_mul_of_pos_left hlin hpos23n
  have hlt2 : (3 * M * 23 ^ n) * 23 < 25 ^ n * 23 := by
    have e1 : (3 * M * 23 ^ n) * 23 = 23 ^ n * (23 * (3 * M)) := by ac_rfl
    rw [e1]
    exact Nat.lt_of_lt_of_le hlt1 hb
  exact Nat.lt_of_mul_lt_mul_right hlt2

/-- Constructive search over a finite list `A` for a non-trivial 3-term AP (`Classical.choice`-free!). -/
def hasDistinctAPBool {n : Nat} (A : List (Vec F3 n)) : Bool :=
  A.any (fun x =>
    A.any (fun y =>
      A.any (fun z =>
        decide (vadd x z = vadd y y ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z))))

theorem exists_distinct_AP_of_not_capset {n : Nat} {A : List (Vec F3 n)}
    (hnod : IsNodup A) (hnot : ¬IsCapSet A) :
    ∃ x y z : Vec F3 n,
      x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ IsThreeTermAP x y z := by
  cases hb : hasDistinctAPBool A with
  | true =>
    simp only [hasDistinctAPBool, List.any_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨x, hx, y, hy, z, hz, hap, hxy, hyz, hxz⟩
    exact ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz, hap⟩
  | false =>
    exfalso
    apply hnot
    rw [isCapSet_iff_no_distinct_AP]
    refine ⟨hnod, ?_⟩
    intro x hx y hy z hz hap ⟨hxy, hyz, hxz⟩
    have htrue : hasDistinctAPBool A = true := by
      simp only [hasDistinctAPBool, List.any_eq_true, decide_eq_true_eq]
      exact ⟨x, hx, y, hy, z, hz, hap, hxy, hyz, hxz⟩
    rw [hb] at htrue
    cases htrue

/-- **Theorem 3 (Constructive Finite-Field Roth Theorem, Quantitative Form)**:
    For every density parameter `M ≥ 1` and every dimension `n ≥ 35 * M`,
    every subset `A ⊆ F_3^n` (`IsNodup A`) of size `|A| ≥ 3^n / M` (`A.length * M ≥ 3^n`)
    contains three pairwise-distinct vectors `x, y, z ∈ A` in 3-term arithmetic progression
    (`x + z = 2y`). -/
theorem finite_field_roth_theorem {M n : Nat} (hM : M ≥ 1) (hn : n ≥ 35 * M)
    (A : List (Vec F3 n)) (hnod : IsNodup A) (hdense : A.length * M ≥ 3 ^ n) :
    ∃ x y z : Vec F3 n,
      x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ IsThreeTermAP x y z := by
  apply exists_distinct_AP_of_not_capset hnod
  intro hcap
  have hdec := capset_density_decay A hcap
  have hgap := exp_gap_threshold hM hn
  have hpos3n : 3 ^ n > 0 := pow_pos_of_pos (by decide) n
  -- Compare `3^n * 25^n` with `(3 * M * 23^n) * 3^n`:
  have hle1 : 3 ^ n * 25 ^ n ≤ (A.length * M) * 25 ^ n :=
    Nat.mul_le_mul_right (25 ^ n) hdense
  have hle2 : (A.length * M) * 25 ^ n ≤ (3 * M * 23 ^ n) * 3 ^ n := by
    have e1 : (A.length * M) * 25 ^ n = M * (A.length * 25 ^ n) := by ac_rfl
    have e2 : (3 * M * 23 ^ n) * 3 ^ n = M * (3 * 23 ^ n * 3 ^ n) := by ac_rfl
    rw [e1, e2]
    exact Nat.mul_le_mul_left M hdec
  have hle : 25 ^ n * 3 ^ n ≤ (3 * M * 23 ^ n) * 3 ^ n := by
    rw [Nat.mul_comm (25 ^ n) (3 ^ n)]
    exact Nat.le_trans hle1 hle2
  have hcontra : 25 ^ n ≤ 3 * M * 23 ^ n :=
    Nat.le_of_mul_le_mul_right hle hpos3n
  omega

end FieldsCapSet
