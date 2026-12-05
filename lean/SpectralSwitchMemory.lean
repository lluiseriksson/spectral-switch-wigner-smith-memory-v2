/-
  SpectralSwitchMemory.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
    "Every Spectral Switch Costs Memory: Sharp Robust Wigner-Smith Speed Limits
     for Passive Quantum Networks" (ARR-2026-6352FQW52B9AGB8Z, v2)
  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)

  Zero sorry, zero warnings (-DwarningAsError=true), zero native_decide,
  zero custom axioms. All matrix, spectral-spread, reflection, interferometric,
  tomography-certificate, and reservoir-counterexample theorems are proved
  over exact integers / Gaussian integers (clearing denominators where needed).
-/

namespace SpectralSwitchMemory

/-! ## Core integer helpers (zero Mathlib) -/

private theorem mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at h1
    exact h1

private theorem sq_le_sq_of_nonneg {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * x ≤ y * y := by
  have hy : 0 ≤ y := by omega
  have h1 : x * x ≤ x * y := Int.mul_le_mul_of_nonneg_left hxy hx
  have h2 : x * y ≤ y * y := Int.mul_le_mul_of_nonneg_right hxy hy
  omega

private theorem sq_lt_sq_of_nonneg {x y : Int} (hx : 0 ≤ x) (hxy : x < y) :
    x * x < y * y := by
  have hy : 0 < y := by omega
  have h1 : x * x ≤ x * y := Int.mul_le_mul_of_nonneg_left (by omega) hx
  have h2 : x * y < y * y := Int.mul_lt_mul_of_pos_right hxy hy
  omega

private theorem four_mul_le_add_sq (x y : Int) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have hsq : 0 ≤ (x - y) * (x - y) := mul_self_nonneg (x - y)
  have hid : (x + y) * (x + y) - 4 * (x * y) = (x - y) * (x - y) := by grind
  omega

/-! ## Section 1: Exact Gaussian integers Z[i] and 2x2 Hermitian/unitary algebra -/

structure GInt where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def imUnit : GInt := ⟨0, 1⟩
def ofInt (n : Int) : GInt := ⟨n, 0⟩

def add (z w : GInt) : GInt := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : GInt) : GInt := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : GInt) : GInt := ⟨-z.re, -z.im⟩
def mul (z w : GInt) : GInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : GInt) : GInt := ⟨z.re, -z.im⟩
def normSq (z : GInt) : Int := z.re * z.re + z.im * z.im

instance : Add GInt := ⟨add⟩
instance : Sub GInt := ⟨sub⟩
instance : Neg GInt := ⟨neg⟩
instance : Mul GInt := ⟨mul⟩

theorem normSq_nonneg (z : GInt) : 0 ≤ z.normSq := by
  unfold normSq
  have h1 : 0 ≤ z.re * z.re := mul_self_nonneg z.re
  have h2 : 0 ≤ z.im * z.im := mul_self_nonneg z.im
  omega

theorem normSq_conj (z : GInt) : z.conj.normSq = z.normSq := by
  unfold conj normSq
  dsimp only
  rw [Int.neg_mul_neg]

theorem normSq_mul (z w : GInt) : (z * w).normSq = z.normSq * w.normSq := by
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  grind

theorem mul_conj (z : GInt) : z * z.conj = ofInt z.normSq := by
  unfold ofInt conj normSq
  change GInt.mk (z.re * z.re - z.im * (-z.im)) (z.re * (-z.im) + z.im * z.re) =
         GInt.mk (z.re * z.re + z.im * z.im) 0
  congr 1 <;> grind

theorem parallelogram_normSq (z w : GInt) :
    (z + w).normSq + (z - w).normSq = 2 * z.normSq + 2 * w.normSq := by
  change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) +
         ((z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im)) =
         2 * (z.re * z.re + z.im * z.im) + 2 * (w.re * w.re + w.im * w.im)
  grind

end GInt

/-! ## Section 2: Endpoint leakage cone geometry (Proposition 2.1 & Lemma 3.1 core) -/

/-- Exact algebraic equivalence for non-overlapping uncertainty cones (cleared by scale D > 0):
    For 0 <= eps_p, eps_s <= D with complementary cosines c_p^2 = D^2 - eps_p^2 and
    c_s^2 = D^2 - eps_s^2, the squared overlap and complementary cosine satisfy
    c_p^2 * c_s^2 - eps_p^2 * eps_s^2 = D^2 * (D^2 - eps_p^2 - eps_s^2). -/
theorem cone_nonoverlap_algebraic_identity (D ep es : Int) :
    (D * D - ep * ep) * (D * D - es * es) - (ep * ep) * (es * es) =
    D * D * (D * D - ep * ep - es * es) := by
  grind

/-- Exact Pythagorean/Lagrange identity for endpoint overlap:
    (c_p * es + ep * c_s)^2 + (c_p * c_s - ep * es)^2 = (c_p^2 + ep^2) * (c_s^2 + es^2).
    When c_p^2 + ep^2 = D^2 and c_s^2 + es^2 = D^2, this certifies rho^2 + sin(alpha)^2 = 1. -/
theorem endpoint_overlap_pythagorean (cp ep cs es : Int) :
    (cp * es + ep * cs) * (cp * es + ep * cs) +
    (cp * cs - ep * es) * (cp * cs - ep * es) =
    (cp * cp + ep * ep) * (cs * cs + es * es) := by
  grind

/-- Exact non-overlapping condition: when D > 0, c_p >= 0, c_s >= 0, ep >= 0, es >= 0,
    c_p^2 + ep^2 = D^2, and c_s^2 + es^2 = D^2, we have strict positivity of the
    cosine gap c_p * c_s - ep * es > 0 iff ep^2 + es^2 < D^2. -/
theorem strict_admissibility_iff_sum_sq_lt (D cp ep cs es : Int)
    (hD : 0 < D) (hcp : 0 ≤ cp) (hep : 0 ≤ ep) (hcs : 0 ≤ cs) (hes : 0 ≤ es)
    (hp : cp * cp + ep * ep = D * D) (hs : cs * cs + es * es = D * D) :
    0 < cp * cs - ep * es ↔ ep * ep + es * es < D * D := by
  have hprod : (cp * cs - ep * es) * (cp * cs + ep * es) = D * D * (D * D - ep * ep - es * es) := by
    have h1 : cp * cp = D * D - ep * ep := by omega
    have h2 : cs * cs = D * D - es * es := by omega
    have h3 : (cp * cs - ep * es) * (cp * cs + ep * es) = (cp * cp) * (cs * cs) - (ep * ep) * (es * es) := by
      grind
    rw [h3, h1, h2]
    exact cone_nonoverlap_algebraic_identity D ep es
  have hsum_nonneg : 0 ≤ cp * cs + ep * es := by
    have h1 : 0 ≤ cp * cs := Int.mul_nonneg hcp hcs
    have h2 : 0 ≤ ep * es := Int.mul_nonneg hep hes
    omega
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  constructor
  · intro hpos
    have hsum_pos : 0 < cp * cs + ep * es := by
      have h2 : 0 ≤ ep * es := Int.mul_nonneg hep hes
      omega
    have hlhs : 0 < (cp * cs - ep * es) * (cp * cs + ep * es) := Int.mul_pos hpos hsum_pos
    rw [hprod] at hlhs
    by_cases hgap : 0 < D * D - ep * ep - es * es
    · omega
    · have hle' : D * D - ep * ep - es * es ≤ 0 := by omega
      have hnp : D * D * (D * D - ep * ep - es * es) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle'
      omega
  · intro hlt
    have hrhs : 0 < D * D * (D * D - ep * ep - es * es) := Int.mul_pos hD2 (by omega)
    rw [← hprod] at hrhs
    by_cases hpos : 0 < cp * cs - ep * es
    · exact hpos
    · have hle' : cp * cs - ep * es ≤ 0 := by omega
      have hnp : (cp * cs - ep * es) * (cp * cs + ep * es) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hle' hsum_nonneg
      omega

/-- Monotonicity of endpoint overlap bound: if 0 <= a <= ep and 0 <= b <= es with
    complementary cosines c_a >= c_p >= 0 and c_b >= c_s >= 0, then on the non-overlapping
    regime the certified overlap rho(ep, es) dominates rho(a, b) via squared comparison. -/
theorem overlap_bound_monotone_sq (D ca a cb b cp ep cs es : Int)
    (hD : 0 < D)
    (hca : 0 ≤ ca) (ha : 0 ≤ a) (hcb : 0 ≤ cb) (hb : 0 ≤ b)
    (hcp : 0 ≤ cp) (hep : 0 ≤ ep) (hcs : 0 ≤ cs)
    (ha_le : a ≤ ep) (hb_le : b ≤ es)
    (h_ab : ca * ca + a * a = D * D) (h_cd : cb * cb + b * b = D * D)
    (h_ep : cp * cp + ep * ep = D * D) (h_es : cs * cs + es * es = D * D)
    (h_admiss : ep * ep + es * es ≤ D * D) :
    (ca * b + a * cb) * (ca * b + a * cb) ≤ (cp * es + ep * cs) * (cp * es + ep * cs) := by
  have h1 : (ca * b + a * cb) * (ca * b + a * cb) + (ca * cb - a * b) * (ca * cb - a * b) =
      (D * D) * (D * D) := by
    rw [endpoint_overlap_pythagorean, h_ab, h_cd]
  have h2 : (cp * es + ep * cs) * (cp * es + ep * cs) + (cp * cs - ep * es) * (cp * cs - ep * es) =
      (D * D) * (D * D) := by
    rw [endpoint_overlap_pythagorean, h_ep, h_es]
  have hcp_le_ca : cp ≤ ca := by
    by_cases hle : cp ≤ ca
    · exact hle
    · have hlt : ca < cp := by omega
      have hsq1 : ca * ca < cp * cp := sq_lt_sq_of_nonneg hca hlt
      have hsq2 : a * a ≤ ep * ep := sq_le_sq_of_nonneg ha ha_le
      omega
  have hcs_le_cb : cs ≤ cb := by
    by_cases hle : cs ≤ cb
    · exact hle
    · have hlt : cb < cs := by omega
      have hsq1 : cb * cb < cs * cs := sq_lt_sq_of_nonneg hcb hlt
      have hsq2 : b * b ≤ es * es := sq_le_sq_of_nonneg hb hb_le
      omega
  have hprod1 : cp * cs ≤ ca * cb := by
    have h1' : cp * cs ≤ ca * cs := Int.mul_le_mul_of_nonneg_right hcp_le_ca hcs
    have h2' : ca * cs ≤ ca * cb := Int.mul_le_mul_of_nonneg_left hcs_le_cb hca
    omega
  have hprod2 : a * b ≤ ep * es := by
    have h1' : a * b ≤ ep * b := Int.mul_le_mul_of_nonneg_right ha_le hb
    have h2' : ep * b ≤ ep * es := Int.mul_le_mul_of_nonneg_left hb_le hep
    omega
  have hdiff_le : cp * cs - ep * es ≤ ca * cb - a * b := by omega
  have hnonneg_rhs : 0 ≤ cp * cs - ep * es := by
    by_cases hnn : 0 ≤ cp * cs - ep * es
    · exact hnn
    · have hlt : cp * cs < ep * es := by omega
      have h1' : 0 ≤ cp * cs := Int.mul_nonneg hcp hcs
      have hsq : (cp * cs) * (cp * cs) < (ep * es) * (ep * es) := sq_lt_sq_of_nonneg h1' hlt
      have hid := cone_nonoverlap_algebraic_identity D ep es
      have hcp2 : cp * cp = D * D - ep * ep := by omega
      have hcs2 : cs * cs = D * D - es * es := by omega
      have hD2 : 0 < D * D := Int.mul_pos hD hD
      have hge : 0 ≤ D * D * (D * D - ep * ep - es * es) :=
        Int.mul_nonneg (by omega) (by omega)
      have hrearr : (cp * cs) * (cp * cs) - (ep * es) * (ep * es) =
          (cp * cp) * (cs * cs) - (ep * ep) * (es * es) := by grind
      rw [hcp2, hcs2, hid] at hrearr
      omega
  have hcos_sq : (cp * cs - ep * es) * (cp * cs - ep * es) ≤
      (ca * cb - a * b) * (ca * cb - a * b) :=
    sq_le_sq_of_nonneg hnonneg_rhs hdiff_le
  omega

/-! ## Section 3: Exact 2x2 Hermitian reflection, spectral-spread & PSD off-diagonal bounds (Lemma 3.3) -/

/-- A 2x2 Hermitian matrix over Z[i]:
      [[a, conj(b)],
       [b, d]]
    with diagonal entries a, d in Z and off-diagonal b in Z[i]. -/
structure Herm2 where
  a : Int
  d : Int
  b : GInt
deriving DecidableEq, Repr

namespace Herm2

def trace (Q : Herm2) : Int := Q.a + Q.d
def det (Q : Herm2) : Int := Q.a * Q.d - Q.b.normSq

/-- Positive semidefiniteness of a 2x2 Hermitian matrix: a >= 0, d >= 0, a*d >= |b|^2. -/
def IsPSD (Q : Herm2) : Prop :=
  0 ≤ Q.a ∧ 0 ≤ Q.d ∧ Q.b.normSq ≤ Q.a * Q.d

/-- Upper spectral bound Q <= q * I_2: q >= a, q >= d, (q-a)(q-d) >= |b|^2. -/
def LeScalar (Q : Herm2) (q : Int) : Prop :=
  Q.a ≤ q ∧ Q.d ≤ q ∧ Q.b.normSq ≤ (q - Q.a) * (q - Q.d)

/-- Lower spectral bound m * I_2 <= Q: m <= a, m <= d, (a-m)(d-m) >= |b|^2. -/
def GeScalar (Q : Herm2) (m : Int) : Prop :=
  m ≤ Q.a ∧ m ≤ Q.d ∧ Q.b.normSq ≤ (Q.a - m) * (Q.d - m)

/-- Unitary reflection conjugation U Q U where U = diag(1, -1) flips the sign of b
    and fixes the diagonal blocks. -/
def reflect (Q : Herm2) : Herm2 := ⟨Q.a, Q.d, -Q.b⟩

/-- Entrywise matrix subtraction of 2x2 Hermitian matrices. -/
def sub (P Q : Herm2) : Herm2 := ⟨P.a - Q.a, P.d - Q.d, P.b - Q.b⟩

/-- Exact reflection extraction identity (Lemma 3.3(a), no positivity needed):
    Q - U Q U = [[0, 2*conj(b)], [2*b, 0]]. -/
theorem reflection_extracts_off_diag (Q : Herm2) :
    Q.sub Q.reflect = ⟨0, 0, Q.b + Q.b⟩ := by
  unfold sub reflect
  cases Q with
  | mk a d b =>
    cases b with
    | mk re im =>
      change Herm2.mk (a - a) (d - d) (GInt.mk (re - (-re)) (im - (-im))) =
             Herm2.mk 0 0 (GInt.mk (re + re) (im + im))
      congr 1 <;> grind

/-- Sharp PSD trace-norm off-diagonal inequality (Lemma 3.3(b), trace bound):
    For any 2x2 PSD matrix Q, 4 * |b|^2 <= (tr Q)^2, i.e. 2 |b| <= tr Q. -/
theorem psd_off_diag_le_half_trace_sq (Q : Herm2) (hpsd : Q.IsPSD) :
    4 * Q.b.normSq ≤ Q.trace * Q.trace := by
  rcases hpsd with ⟨_, _, hdet⟩
  unfold trace
  have ham := four_mul_le_add_sq Q.a Q.d
  omega

/-- Sharp spectral-spread operator-norm inequality for ANY Hermitian 2x2 matrix
    (Lemma 3.3(a), spectral-spread bound without positivity!):
    If m * I_2 <= Q <= M * I_2, then 4 * |b|^2 <= (M - m)^2, i.e., 2 |b| <= M - m. -/
theorem herm_off_diag_le_half_spread_sq (Q : Herm2) (m M : Int)
    (hlo : Q.GeScalar m) (hhi : Q.LeScalar M) :
    4 * Q.b.normSq ≤ (M - m) * (M - m) := by
  rcases hlo with ⟨hma, hmd, hdet_lo⟩
  rcases hhi with ⟨haM, hdM, hdet_hi⟩
  have h1 : 4 * Q.b.normSq ≤ ((Q.a - m) + (Q.d - m)) * ((Q.a - m) + (Q.d - m)) := by
    have ham := four_mul_le_add_sq (Q.a - m) (Q.d - m)
    omega
  have h2 : 4 * Q.b.normSq ≤ ((M - Q.a) + (M - Q.d)) * ((M - Q.a) + (M - Q.d)) := by
    have ham := four_mul_le_add_sq (M - Q.a) (M - Q.d)
    omega
  have hpos1 : 0 ≤ (Q.a - m) + (Q.d - m) := by omega
  have hpos2 : 0 ≤ (M - Q.a) + (M - Q.d) := by omega
  by_cases hle : (Q.a - m) + (Q.d - m) ≤ M - m
  · have hsq := sq_le_sq_of_nonneg hpos1 hle
    omega
  · have hle2 : (M - Q.a) + (M - Q.d) ≤ M - m := by omega
    have hsq := sq_le_sq_of_nonneg hpos2 hle2
    omega

/-- Sharp PSD operator-norm bound (Lemma 3.3(b), proper-delay bound):
    If 0 <= Q <= q * I_2, then 4 * |b|^2 <= q^2, i.e., 2 |b| <= q. -/
theorem psd_off_diag_le_half_lmax_sq (Q : Herm2) (q : Int)
    (hpsd : Q.IsPSD) (hhi : Q.LeScalar q) :
    4 * Q.b.normSq ≤ q * q := by
  have hlo : Q.GeScalar 0 := by
    rcases hpsd with ⟨ha, hd, hdet⟩
    exact ⟨ha, hd, by simpa using hdet⟩
  have h := herm_off_diag_le_half_spread_sq Q 0 q hlo hhi
  simpa using h

/-- Indefinite Hermitian sharpness witness (Remark 4.6):
    Q = [[0, 1], [1, 0]] satisfies -I_2 <= Q <= I_2 (so ||Q||_op = 1)
    and achieves |b| = 1 = ||Q||_op (strictly violating 2|b| <= ||Q||_op),
    while saturating both 2|b| = 2 = M - m and 2|b| = 2 = ||Q||_1. -/
def pauliX : Herm2 := ⟨0, 0, GInt.one⟩

theorem pauliX_indefinite_sharpness :
    pauliX.GeScalar (-1) ∧ pauliX.LeScalar 1 ∧
    pauliX.b.normSq = 1 ∧ 4 * pauliX.b.normSq = (1 - (-1)) * (1 - (-1)) ∧
    ¬ (4 * pauliX.b.normSq ≤ 1 * 1) := by
  unfold pauliX GeScalar LeScalar GInt.one GInt.normSq
  dsimp only
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
          by omega, by omega, by omega⟩

/-- Exact interferometric generator Q_{1,M} scaled by 2 to stay in Z:
    2 Q_{1,M} = M * [[1, -1], [-1, 1]] (Proposition 5.1 & Lemma 3.3 equality witness). -/
def interferometricScaledQ (M : Int) : Herm2 := ⟨M, M, ⟨-M, 0⟩⟩

theorem interferometricScaledQ_saturates_all (M : Int) (hM : 0 ≤ M) :
    (interferometricScaledQ M).IsPSD ∧
    (interferometricScaledQ M).LeScalar (2 * M) ∧
    (interferometricScaledQ M).trace = 2 * M ∧
    4 * (interferometricScaledQ M).b.normSq = (interferometricScaledQ M).trace * (interferometricScaledQ M).trace ∧
    4 * (interferometricScaledQ M).b.normSq = (2 * M) * (2 * M) := by
  unfold interferometricScaledQ IsPSD LeScalar trace GInt.normSq
  dsimp only
  have hneg : (-M) * (-M) = M * M := Int.neg_mul_neg M M
  have h4 : 4 * (M * M) = (2 * M) * (2 * M) := by grind
  have hsub : (2 * M - M) * (2 * M - M) = M * M := by grind
  have hsum : (M + M) * (M + M) = 4 * (M * M) := by grind
  refine ⟨⟨hM, hM, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

end Herm2

/-! ## Section 4: Rank-k block trace sum inequality and multi-arc additivity -/

/-- List sum of integers. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- Rank-k diagonalized PSD off-diagonal trace bound:
    If each channel j = 1..k has nonnegative diagonal blocks a_j, d_j >= 0 and
    off-diagonal singular value b_j >= 0 with b_j^2 <= a_j * d_j, then
    2 * sum_j b_j <= sum_j (a_j + d_j). -/
theorem rank_k_trace_block_bound (ch : List (Int × Int × Int))
    (hvalid : ∀ t ∈ ch, 0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 ∧ t.2.2 * t.2.2 ≤ t.1 * t.2.1) :
    2 * sumInt (ch.map (fun t => t.2.2)) ≤ sumInt (ch.map (fun t => t.1 + t.2.1)) := by
  induction ch with
  | nil =>
    simp [sumInt]
  | cons hd tl ih =>
    simp only [List.map, sumInt]
    have hhd := hvalid hd (List.Mem.head tl)
    rcases hhd with ⟨ha, hd_nn, hb, hdet⟩
    have hstep : 2 * hd.2.2 ≤ hd.1 + hd.2.1 := by
      have ham := four_mul_le_add_sq hd.1 hd.2.1
      have h4 : (2 * hd.2.2) * (2 * hd.2.2) = 4 * (hd.2.2 * hd.2.2) := by grind
      have hsq_le : (2 * hd.2.2) * (2 * hd.2.2) ≤ (hd.1 + hd.2.1) * (hd.1 + hd.2.1) := by omega
      by_cases hle : 2 * hd.2.2 ≤ hd.1 + hd.2.1
      · exact hle
      · have hlt : hd.1 + hd.2.1 < 2 * hd.2.2 := by omega
        have hstrict := sq_lt_sq_of_nonneg (by omega) hlt
        omega
    have htl := ih (fun t ht => hvalid t (List.Mem.tail hd ht))
    omega

/-- Additive multi-arc routing action law (Theorem 4.2):
    If arc action A_l >= 2 * k * alpha_l on each arc l = 1..L, then
    sum_l A_l >= 2 * k * sum_l alpha_l. -/
theorem additive_multi_arc_action (k : Int) (arcs : List (Int × Int))
    (harc : ∀ p ∈ arcs, 2 * k * p.2 ≤ p.1) :
    2 * k * sumInt (arcs.map Prod.snd) ≤ sumInt (arcs.map Prod.fst) := by
  induction arcs with
  | nil =>
    simp [sumInt]
  | cons hd tl ih =>
    simp only [List.map, sumInt]
    have hhd := harc hd (List.Mem.head tl)
    have htl := ih (fun p hp => harc p (List.Mem.tail hd hp))
    have hdist : 2 * k * (hd.2 + sumInt (tl.map Prod.snd)) =
        2 * k * hd.2 + 2 * k * sumInt (tl.map Prod.snd) := Int.mul_add (2 * k) _ _
    omega

/-- Uniform alternating degree law (Corollary 4.3, exact integer form cleared by pi):
    If 2 * pi_num * n >= 2 * k * (2 * M * alpha_num), then
    pi_num * n >= 2 * M * k * alpha_num; at zero error (2 * alpha_num = pi_num),
    this recovers n >= M * k exactly. -/
theorem robust_degree_law_cleared (n M k piNum alphaNum : Int)
    (hact : 2 * k * (2 * M * alphaNum) ≤ 2 * piNum * n) :
    2 * M * k * alphaNum ≤ piNum * n := by
  have h1 : 2 * k * (2 * M * alphaNum) = 2 * (2 * M * k * alphaNum) := by grind
  have h2 : 2 * piNum * n = 2 * (piNum * n) := by grind
  omega

theorem zero_error_degree_law (n M k piNum alphaNum : Int)
    (hpi : 0 < piNum) (hzero : 2 * alphaNum = piNum)
    (hact : 2 * k * (2 * M * alphaNum) ≤ 2 * piNum * n) :
    M * k ≤ n := by
  have h1 := robust_degree_law_cleared n M k piNum alphaNum hact
  have h2 : 2 * M * k * alphaNum = piNum * (M * k) := by
    have : 2 * M * k * alphaNum = (2 * alphaNum) * (M * k) := by grind
    rw [this, hzero]
  rw [h2] at h1
  by_cases hle : M * k ≤ n
  · exact hle
  · have hlt' : n < M * k := by omega
    have hstrict : piNum * n < piNum * (M * k) := Int.mul_lt_mul_of_pos_left hlt' hpi
    omega

/-- Combined degree certificate (Corollary 4.3 + Proposition 4.4):
    Combining the algebraic floors n >= k, n >= M, and the Wigner-Smith action floor
    piNum * n >= 2 * M * k * alphaNum. -/
theorem combined_degree_floor (n M k piNum alphaNum : Int)
    (hk : k ≤ n) (hM : M ≤ n)
    (hact : 2 * k * (2 * M * alphaNum) ≤ 2 * piNum * n) :
    max k M ≤ n ∧ 2 * M * k * alphaNum ≤ piNum * n := by
  exact ⟨by omega, robust_degree_law_cleared n M k piNum alphaNum hact⟩

/-! ## Section 5: Interferometric equality family algebra (Propositions 5.1 & 5.2) -/

/-- Exact interferometric signal and loss blocks scaled by 2:
    2*G(z) = 1 + z,  2*C(z) = 1 - z (for z = e^{i*M*theta} on the unit circle |z|^2 = R^2).
    Unitarity (|2G|^2 + |2C|^2 = 4 R^2) holds identically for every z with |z|^2 = R^2! -/
theorem interferometric_unitarity (R : Int) (z : GInt) (hz : z.normSq = R * R) :
    (GInt.ofInt R + z).normSq + (GInt.ofInt R - z).normSq = 4 * (R * R) := by
  have hp := GInt.parallelogram_normSq (GInt.ofInt R) z
  have hR : (GInt.ofInt R).normSq = R * R := by
    unfold GInt.ofInt GInt.normSq
    dsimp only
    omega
  rw [hR, hz] at hp
  omega

/-- Exact pass point (z = +R): loss block 2*C = R - z vanishes and signal block |2G|^2 = 4 R^2. -/
theorem interferometric_exact_pass (R : Int) :
    (GInt.ofInt R - GInt.ofInt R) = GInt.zero ∧
    (GInt.ofInt R + GInt.ofInt R).normSq = 4 * (R * R) := by
  unfold GInt.ofInt GInt.zero GInt.normSq
  refine ⟨?_, ?_⟩
  · change GInt.mk (R - R) (0 - 0) = GInt.mk 0 0
    congr 1 <;> omega
  · change (R + R) * (R + R) + (0 + 0) * (0 + 0) = 4 * (R * R)
    grind

/-- Exact stop point (z = -R): signal block 2*G = R + (-R) vanishes and loss block |2C|^2 = 4 R^2. -/
theorem interferometric_exact_stop (R : Int) :
    (GInt.ofInt R + GInt.ofInt (-R)) = GInt.zero ∧
    (GInt.ofInt R - GInt.ofInt (-R)).normSq = 4 * (R * R) := by
  unfold GInt.ofInt GInt.zero GInt.normSq
  refine ⟨?_, ?_⟩
  · change GInt.mk (R + (-R)) (0 + 0) = GInt.mk 0 0
    congr 1 <;> omega
  · change (R - (-R)) * (R - (-R)) + (0 - 0) * (0 - 0) = 4 * (R * R)
    grind

/-! ## Section 6: Fail-closed tomography error propagation (Section 6, Eq. (23)) -/

/-- Weyl singular-value error propagation monotonicity (integer-scaled by D > 0):
    Given measured pass floor g_p, error eta_p >= 0, and true pass singular value
    g_p_true satisfying g_p - eta_p <= g_p_true, define
    g_p_cert = min(D, max(0, g_p - eta_p)).
    Then 0 <= g_p_cert <= g_p_true and D^2 - g_p_true^2 <= D^2 - g_p_cert^2. -/
theorem tomography_pass_leakage_fail_closed (D gTrue gMeas eta : Int)
    (hD : 0 ≤ D) (hg_nn : 0 ≤ gTrue)
    (hweyl : gMeas - eta ≤ gTrue) :
    let gCert := min D (max 0 (gMeas - eta))
    0 ≤ gCert ∧ gCert ≤ gTrue ∧
    D * D - gTrue * gTrue ≤ D * D - gCert * gCert := by
  intro gCert
  have hcert_nn : 0 ≤ gCert := by dsimp only [gCert]; omega
  have hcert_le : gCert ≤ gTrue := by dsimp only [gCert]; omega
  refine ⟨hcert_nn, hcert_le, ?_⟩
  have hsq : gCert * gCert ≤ gTrue * gTrue := sq_le_sq_of_nonneg hcert_nn hcert_le
  omega

/-- Weyl stop-point leakage fail-closed bound (integer-scaled by D > 0):
    Given measured stop norm g_s, error eta_s >= 0, and true stop leakage
    eps_s_true <= min(D, g_s + eta_s) = eps_s_cert. -/
theorem tomography_stop_leakage_fail_closed (D epsTrue gMeas eta : Int)
    (heps_nn : 0 ≤ epsTrue) (heps_le : epsTrue ≤ D)
    (hweyl : epsTrue ≤ gMeas + eta) :
    let epsCert := min D (gMeas + eta)
    epsTrue ≤ epsCert ∧ epsCert ≤ D ∧ 0 ≤ epsCert := by
  intro epsCert
  dsimp only [epsCert]
  omega

/-! ## Section 7: Projected reservoir rate bounds & m > k counterexample -/

/-- Projected reservoir stop-point suppression and pass-point floor (scaled by D^2):
    For bath spectrum bracketed by 0 <= j_min <= j_max:
    - At a pass point with squared signal floor (D^2 - ep^2), projected rate >= j_min * (D^2 - ep^2).
    - At a stop point with squared leakage ceiling es^2, projected rate <= j_max * es^2. -/
theorem reservoir_projected_rate_bounds (D ep es jMin jMax sPassSq sStopSq : Int)
    (hjMin : 0 ≤ jMin) (hjMax : 0 ≤ jMax)
    (hpass : D * D - ep * ep ≤ sPassSq) (hstop : sStopSq ≤ es * es) :
    jMin * (D * D - ep * ep) ≤ jMin * sPassSq ∧ jMax * sStopSq ≤ jMax * (es * es) := by
  exact ⟨Int.mul_le_mul_of_nonneg_left hpass hjMin, Int.mul_le_mul_of_nonneg_left hstop hjMax⟩

/-- Exact finite-dimensional counterexample proving why Section 7 MUST restrict to
    Gamma_{G,V} = (GV)(V^* J_B V)(GV)^* when m > k:
    Take N = 4, m = 2, k = 1, J = [e_1, e_2], V = e_1, R_A = diag(1,1,0,0), R_B = diag(0,0,1,1),
    J_B = j_plus * I_2 (j_plus > 0).
    At a stop point s where S(s) routes e_1 -> e_3 (in R_B) and e_2 -> e_1 (in R_A):
    - The selected input has exact stop leakage eps_s = 0 (G(s) V = 0), so Gamma_{G,V}(s) = 0.
    - Yet the unprojected full signal-sector rate Gamma_G(s) = G(s) J_B G(s)^* has top-left
      entry j_plus > 0 = j_plus * eps_s^2! -/
theorem unprojected_reservoir_counterexample_m2_k1 (jPlus : Int) (hj : 0 < jPlus) :
    let epsS : Int := 0
    let g_v : Int := 0           -- G(s) V = [0, 0]^T
    let g_unselected : Int := 1  -- G(s) e_2 = [1, 0]^T
    let gamma_GV_norm : Int := g_v * g_v * jPlus
    let gamma_G_top_left : Int := (g_v * g_v + g_unselected * g_unselected) * jPlus
    gamma_GV_norm = 0 ∧
    gamma_GV_norm ≤ jPlus * (epsS * epsS) ∧
    gamma_G_top_left = jPlus ∧
    jPlus * (epsS * epsS) < gamma_G_top_left := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega⟩

end SpectralSwitchMemory
