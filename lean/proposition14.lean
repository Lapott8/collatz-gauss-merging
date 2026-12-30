/-
  PROPOSITION 14 (with Theorems 7, 10, 11 and 12, which are needed to prove it). Collatz on the Gaussian integers.
  New statements, all at the end of the file (Proposition 6.3 of the paper):
    prop14_a    the mean number of active times at level 0 is finite, and at least 1 for d ≠ 0
    prop14_b    P(N > j)/h(j) tends to E[Z], with h(j) = C(2j,j)/4^j
    prop14_c    liminf k(1-f_k)² ≥ 6 · lim n h(n)² · E[Z]²   (lim n h(n)² = 1/π by Wallis: comment only)
    prop14_138  for every d ≠ 0: (1-f_k) √k ≥ 1.38 for large k
    prop14_230  for d = 1:       (1-f_k) √k ≥ 2.30 for large k
  The factor 8, that is that the limit is √(8/π) E[Z], is not proved here (nor anywhere else).
  Lean 4.33, without Mathlib. To check it: lean proposition14.lean
-/
/-
  THEOREM 10 (Theorem 5.1 of the paper). Collatz on the Gaussian integers, map T: T(z) = z/π if z is even, 3z + u(z) otherwise,
  with π = 1+i and u(z) the unit congruent to z modulo π³.
  For every distance d, the proportion of classes modulo π^k in which z and z+d merge tends to 1 as k → ∞.
  Lean 4.33, without Mathlib. To check it: lean theorem10.lean
  Final statements at the end: classes_ok (what the classes are), theorem10, and theorem10_paper, which
  uses the definition of f_k in the paper (merging decided with at most k digits).
  Structure: Theorem 7, clock, abstract tree (merging_certain), orbits digit by digit, function W
  that decreases on average (W_sup), bounded states (rag), final count.
-/
/-- Gaussian integers: re + im·i -/
@[ext] structure G where
  re : Int
  im : Int
deriving DecidableEq, Repr
namespace G
instance (n : Nat) : OfNat G n := ⟨⟨n,0⟩⟩
instance : NatCast G := ⟨fun n => ⟨n,0⟩⟩
instance : IntCast G := ⟨fun n => ⟨n,0⟩⟩
instance : Add G := ⟨fun a b => ⟨a.re+b.re, a.im+b.im⟩⟩
instance : Neg G := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub G := ⟨fun a b => ⟨a.re-b.re, a.im-b.im⟩⟩
instance : Mul G := ⟨fun a b => ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩⟩
@[simp] theorem re_0 : (0 : G).re = 0 := rfl
@[simp] theorem im_0 : (0 : G).im = 0 := rfl
@[simp] theorem re_1 : (1 : G).re = 1 := rfl
@[simp] theorem im_1 : (1 : G).im = 0 := rfl
@[simp] theorem re_2 : (2 : G).re = 2 := rfl
@[simp] theorem im_2 : (2 : G).im = 0 := rfl
@[simp] theorem re_3 : (3 : G).re = 3 := rfl
@[simp] theorem im_3 : (3 : G).im = 0 := rfl
@[simp] theorem natCast_re (n : Nat) : (n : G).re = n := rfl
@[simp] theorem natCast_im (n : Nat) : (n : G).im = 0 := rfl
@[simp] theorem add_re (a b : G) : (a+b).re = a.re+b.re := rfl
@[simp] theorem add_im (a b : G) : (a+b).im = a.im+b.im := rfl
@[simp] theorem sub_re (a b : G) : (a-b).re = a.re-b.re := rfl
@[simp] theorem sub_im (a b : G) : (a-b).im = a.im-b.im := rfl
@[simp] theorem neg_re (a : G) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : G) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : G) : (a*b).re = a.re*b.re-a.im*b.im := rfl
@[simp] theorem mul_im (a b : G) : (a*b).im = a.re*b.im+a.im*b.re := rfl
def npow (a : G) : Nat → G
  | 0 => 1
  | n+1 => npow a n * a
instance : HPow G Nat G := ⟨npow⟩
instance : SMul Nat G := ⟨fun n a => (n:G)*a⟩
instance : SMul Int G := ⟨fun n a => (n:G)*a⟩
instance : Lean.Grind.CommRing G where
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> omega
  add_assoc a b c := by ext <;> simp <;> omega
  mul_assoc a b c := by ext <;> simp <;> grind
  mul_one a := by ext <;> simp
  one_mul a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> grind
  right_distrib a b c := by ext <;> simp <;> grind
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  pow_zero a := rfl
  pow_succ a n := rfl
  neg_add_cancel a := by ext <;> simp <;> omega
  sub_eq_add_neg a b := by ext <;> simp <;> omega
  neg_zsmul i a := by
    ext
    · show (-i)*a.re - 0*a.im = -(i*a.re-0*a.im); grind
    · show (-i)*a.im + 0*a.re = -(i*a.im+0*a.re); grind
  mul_comm a b := by ext <;> simp <;> grind

/-- π = 1 + i -/
def p : G := ⟨1,1⟩
@[simp] theorem p_re : p.re = 1 := rfl
@[simp] theorem p_im : p.im = 1 := rfl
theorem p4 : p^4 = -4 := by decide
/-- z is divisible by π -/
def Even (z : G) : Prop := (z.re + z.im) % 2 = 0
instance (z : G) : Decidable (Even z) := inferInstanceAs (Decidable (_ = _))
/-- division by π (exact if z is even) -/
def halve (z : G) : G := ⟨(z.re+z.im)/2, (z.im-z.re)/2⟩
/-- the unit u(z): s = 1 if a+b ≡ 1 mod 4, otherwise -1; u = s if a is odd, s·i if b is odd -/
def u (z : G) : G :=
  let s : Int := if (z.re+z.im) % 4 = 1 then 1 else -1
  if z.re % 2 = 1 then ⟨s,0⟩ else ⟨0,s⟩
/-- the map T -/
def T (z : G) : G := if Even z then halve z else 3*z + u z
/-- division time: 3z+u if needed, then one division -/
def V (z : G) : G := if Even z then halve z else halve (3*z + u z)
/-- n steps of V -/
def Vn : Nat → G → G
  | 0, z => z
  | n+1, z => Vn n (V z)
/-- how many of the first n steps of V used 3z+u -/
def od : Nat → G → Nat
  | 0, _ => 0
  | n+1, z => (if Even z then 0 else 1) + od n (V z)
def Tn : Nat → G → G
  | 0, z => z
  | n+1, z => Tn n (T z)
/-- how many divisions in the first n steps of T -/
def dv : Nat → G → Nat
  | 0, _ => 0
  | n+1, z => (if Even z then 1 else 0) + dv n (T z)
def IsU (e : G) : Prop := e = 1 ∨ e = -1 ∨ e = ⟨0,1⟩ ∨ e = ⟨0,-1⟩
instance (e : G) : Decidable (IsU e) := inferInstanceAs (Decidable (_ ∨ _))
def nsq (z : G) : Int := z.re*z.re + z.im*z.im

theorem even_iff (z : G) : Even z ↔ ∃ t, z = p*t := by
  constructor
  · intro h; refine ⟨halve z, ?_⟩; unfold Even at h; ext <;> simp [halve] <;> omega
  · rintro ⟨t, rfl⟩; unfold Even; simp; omega
theorem dim_p (t : G) : halve (p*t) = t := by ext <;> simp [halve] <;> omega
theorem p_cancel {a b : G} (h : p*a = p*b) : a = b := by rw [← dim_p a, h, dim_p]
theorem V_even (t : G) : V (p*t) = t := by
  have : Even (p*t) := (even_iff _).2 ⟨t, rfl⟩
  simp [V, this, dim_p]
theorem isU_odd {e t : G} (h : IsU e) : ¬ Even (e + p*t) := by
  unfold Even; rcases h with h|h|h|h <;> subst h <;> simp <;> omega
theorem u_isU (z : G) : IsU (u z) := by
  unfold u IsU; simp only []; split <;> split <;> simp <;> decide
theorem u_spec {e : G} (t : G) (h : IsU e) : u (e + p^3*t) = e := by
  have h3 : p^3 = ⟨-2,2⟩ := by decide
  rw [h3]
  rcases h with h|h|h|h <;> subst h <;> unfold u <;> simp <;> (split <;> split <;> (ext <;> simp <;> omega))
theorem odd_form (z : G) (h : ¬ Even z) : ∃ t, z = u z + p^3*t := by
  have h3 : p^3 = ⟨-2,2⟩ := by decide
  rw [h3]
  refine ⟨⟨((z-u z).im-(z-u z).re)/4, -((z-u z).re+(z-u z).im)/4⟩, ?_⟩
  unfold Even at h
  unfold u; simp only []
  split <;> split <;> (ext <;> simp <;> omega)
theorem V_odd {e : G} (t : G) (h : IsU e) : V (e + p^3*t) = p^2*(3*t - p*e) := by
  have h1 : ¬ Even (e + p^3*t) := by
    have := isU_odd (t := p^2*t) h
    rwa [show p*(p^2*t) = p^3*t by grind] at this
  simp only [V, h1, if_false, u_spec t h]
  rw [show 3*(e+p^3*t)+e = p*(p^2*(3*t - p*e)) by have := p4; grind, dim_p]
theorem odd_not {e : G} (t : G) (h : IsU e) : ¬ Even (e + p^3*t) := by
  have := isU_odd (t := p^2*t) h
  rwa [show p*(p^2*t) = p^3*t by grind] at this
theorem even_yes (t : G) : Even (p*t) := (even_iff _).2 ⟨t, rfl⟩

theorem Vn_add (m n : Nat) (z : G) : Vn (m+n) z = Vn n (Vn m z) := by
  induction m generalizing z with
  | zero => simp [Vn]
  | succ m ih => rw [Nat.succ_add]; simp [Vn, ih]
theorem od_add (m n : Nat) (z : G) : od (m+n) z = od m z + od n (Vn m z) := by
  induction m generalizing z with
  | zero => simp [Vn, od]
  | succ m ih => rw [Nat.succ_add]; simp [Vn, od, ih]; omega
theorem Vn_pow (n : Nat) (t : G) : Vn n (p^n*t) = t ∧ od n (p^n*t) = 0 := by
  induction n generalizing t with
  | zero => simp [Vn, od]; grind
  | succ n ih =>
    have : p^(n+1)*t = p*(p^n*t) := by grind
    simp [Vn, od, this, V_even, even_yes, ih]
theorem Vn_one (z : G) : Vn 1 z = V z := rfl
theorem od_one (z : G) : od 1 z = if Even z then 0 else 1 := by simp [od]
/-- V and T: n steps of V are n + (number of 3z+u) steps of T, with n divisions -/
theorem Tn_add (m n : Nat) (z : G) : Tn (m+n) z = Tn n (Tn m z) := by
  induction m generalizing z with
  | zero => simp [Tn]
  | succ m ih => rw [Nat.succ_add]; simp [Tn, ih]
theorem T_odd_even (z : G) (h : ¬ Even z) : Even (T z) := by
  obtain ⟨t, ht⟩ := odd_form z h
  have hu := u_isU z
  simp only [T, h, if_false]
  rw [even_iff]
  refine ⟨p^2*(3*t - p*u z), ?_⟩
  have := p4
  generalize u z = e at *
  subst ht; grind
theorem Vn_Tn (n : Nat) (z : G) : Vn n z = Tn (n + od n z) z ∧ dv (n + od n z) z = n := by
  induction n generalizing z with
  | zero => simp [Vn, od, Tn, dv]
  | succ n ih =>
    by_cases h : Even z
    · have hV : V z = T z := by simp [V, T, h]
      simp only [Vn, od, h, if_true, hV]
      rw [show n+1+(0+od n (T z)) = (n + od n (T z))+1 by omega]
      simp only [Tn, dv, h, if_true, (ih (T z)).2]
      exact ⟨(ih (T z)).1, by omega⟩
    · have h2 := T_odd_even z h
      have hV : V z = T (T z) := by
        rw [show T (T z) = halve (T z) from if_pos h2]
        simp [V, T, h]
      simp only [Vn, od, h, if_false, hV]
      rw [show n+1+(1+od n (T (T z))) = (n + od n (T (T z)))+1+1 by omega]
      simp only [Tn, dv, h, h2, if_true, if_false, (ih (T (T z))).2]
      exact ⟨(ih _).1, by omega⟩

/-- Merging guaranteed on the whole class r mod π^K, for the pair (v, 3^k v + c):
    after N divisions the two numbers coincide and the counts of 3z+u steps differ by k. -/
def Fus (k : Nat) (c : G) (K : Nat) (r : G) : Prop :=
  ∃ N, ∀ t, Vn N (r + p^K*t) = Vn N (3^k*(r + p^K*t) + c) ∧
    od N (r + p^K*t) = k + od N (3^k*(r + p^K*t) + c)

theorem inv3 (m : Nat) : ∃ y s : G, 3*y = 1 + p^m*s := by
  induction m with
  | zero => exact ⟨0, -1, by grind⟩
  | succ m ih =>
    obtain ⟨y, s, h⟩ := ih
    refine ⟨y + p^m*s, -(p^3*s), ?_⟩
    have := p4; grind
theorem inv3q (q m : Nat) : ∃ y s : G, 3^q*y = 1 + p^m*s := by
  induction q with
  | zero => exact ⟨1, 0, by grind⟩
  | succ q ih =>
    obtain ⟨y, s, h⟩ := ih
    obtain ⟨y', s', h'⟩ := inv3 m
    refine ⟨y*y', s + s' + p^m*(s*s'), ?_⟩
    have : (3:G)^(q+1)*(y*y') = (3^q*y)*(3*y') := by grind
    rw [this, h, h']; grind

/-- gluing: the wanted class is reached by choosing the digits not read yet -/
theorem glue {k k' J j i q K' : Nat} {c c' r1 g r' x : G}
    (hK : i ≤ K') (hr : r' = g + p^i*x) (hF : Fus k' c' K' r')
    (hs : (∀ t, Vn j (r1+p^J*t) = g + p^i*(3^q*t) ∧
              Vn j (3^k*(r1+p^J*t)+c) = 3^k'*(g + p^i*(3^q*t)) + c' ∧
              od j (r1+p^J*t) + k' = k + od j (3^k*(r1+p^J*t)+c)) ∨
          (∀ t, Vn j (3^k*(r1+p^J*t)+c) = g + p^i*(3^q*t) ∧
              Vn j (r1+p^J*t) = 3^k'*(g + p^i*(3^q*t)) + c' ∧
              od j (r1+p^J*t) = k + k' + od j (3^k*(r1+p^J*t)+c))) :
    ∃ t0 s0, Fus k c (J + (K'-i)) (r1 + p^J*t0) ∧ g + p^i*(3^q*t0) = r' + p^K'*s0 := by
  obtain ⟨m, rfl⟩ : ∃ m, K' = i + m := ⟨K'-i, by omega⟩
  obtain ⟨y, s, hy⟩ := inv3q q m
  rw [show i + m - i = m by omega]
  have key : ∀ t, g + p^i*(3^q*(y*x + p^m*t)) = r' + p^(i+m)*(s*x + 3^q*t) := by
    intro t
    rw [show (3:G)^q*(y*x+p^m*t) = (3^q*y)*x + p^m*(3^q*t) by grind, hy, hr,
      show p^(i+m) = p^i*p^m by grind]
    grind
  refine ⟨y*x, s*x, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hF
    refine ⟨j+N, fun t => ?_⟩
    have e1 : r1 + p^J*(y*x) + p^(J+m)*t = r1 + p^J*(y*x + p^m*t) := by
      rw [show p^(J+m) = p^J*p^m by grind]; grind
    rw [e1]
    have h2 := hN (s*x + 3^q*t)
    rw [← key t] at h2
    rcases hs with hs | hs <;> obtain ⟨a, b, o⟩ := hs (y*x + p^m*t)
    · rw [Vn_add, Vn_add, od_add, od_add, a, b]
      exact ⟨h2.1, by omega⟩
    · rw [Vn_add, Vn_add, od_add, od_add, a, b]
      exact ⟨h2.1.symm, by omega⟩
  · have := key 0
    rw [show y*x + p^m*0 = y*x by grind] at this
    rw [this]; grind

theorem pow3 (k : Nat) : ∃ e q : G, (e = 1 ∨ e = -1) ∧ (3:G)^k = e - p^4*q := by
  induction k with
  | zero => exact ⟨1, 0, .inl rfl, by grind⟩
  | succ k ih =>
    obtain ⟨e, q, he, h⟩ := ih
    refine ⟨-e, 3*q + e, by grind, ?_⟩
    have : (3:G)^(k+1) = 3^k*3 := by grind
    rw [this, h]; have := p4; grind
theorem isU_neg {e : G} (h : IsU e) : IsU (-e) := by
  rcases h with h|h|h|h <;> subst h <;> decide
theorem isU_mul {a b : G} (ha : a = 1 ∨ a = -1) (h : IsU b) : IsU (a*b) := by
  rcases ha with ha|ha <;> subst ha <;> rcases h with h|h|h|h <;> subst h <;> decide

/-- three steps from an odd starting point -/
theorem V3_odd {e : G} (t : G) (h : IsU e) :
    Vn 3 (e + p^3*t) = 3*t - p*e ∧ od 3 (e + p^3*t) = 1 := by
  have a := V_odd t h
  have b := Vn_pow 2 (3*t - p*e)
  simp only [Vn, od] at *
  simp only [a, odd_not t h, if_false]
  exact ⟨b.1, by omega⟩

/-- c even: divide -/
theorem blockE {k K' : Nat} {c1 r' : G} (hF : Fus k c1 K' r') :
    ∃ t0 s0, Fus k (p*c1) (1+K') (p*t0) ∧ t0 = r' + p^K'*s0 := by
  have h := glue (k := k) (c := p*c1) (J := 1) (j := 1) (i := 0) (q := 0) (r1 := 0) (g := 0)
    (x := r') (Nat.zero_le _) (by grind) hF (.inl fun t => by
      have e1 : (0:G) + p^1*t = p*t := by grind
      have e2 : 3^k*(p*t) + p*c1 = p*(3^k*t + c1) := by grind
      simp only [e1, e2, Vn, od, V_even, even_yes, if_true]
      refine ⟨by grind, by grind, by omega⟩)
  obtain ⟨t0, s0, h1, h2⟩ := h
  refine ⟨t0, s0, ?_, by grind⟩
  rw [show p*t0 = 0 + p^1*t0 by grind]; simpa using h1

/-- c odd, level k+1: go down to level k -/
theorem blockO {k : Nat} {c : G} (hc : ¬ Even c) :
    ∃ e c', IsU e ∧ p^3*c' = c - 3^k*e ∧ ∀ K' r', Fus k c' K' r' → ∃ r, Fus (k+1) c (3+K') r := by
  obtain ⟨d, hd⟩ := odd_form c hc
  obtain ⟨a, q, ha, h3⟩ := pow3 (k+1)
  have hu := u_isU c
  generalize u c = f at *
  have he : IsU (-(a*f)) := isU_neg (isU_mul ha hu)
  have haa : a*a = 1 := by rcases ha with h|h <;> subst h <;> decide
  have hk : (3:G)^(k+1) = 3*3^k := by grind
  refine ⟨-(a*f), d + p*q*a*f - p*(3^k*(a*f)), he, ?_, ?_⟩
  · have := p4; subst hd; grind
  intro K' r' hF
  have h := glue (k := k+1) (c := c) (J := 3) (j := 3) (i := 0) (q := 1) (r1 := -(a*f))
    (g := -(p*(-(a*f)))) (x := r' + p*(-(a*f))) (Nat.zero_le _) (by grind) hF (.inl fun t => by
      have e2 : 3^(k+1)*(-(a*f)+p^3*t) + c = p^3*(3^(k+1)*t + d + p*q*a*f) := by
        have := p4
        have h5 : (3:G)^(k+1)*(-(a*f)) = -f + p^4*q*a*f := by rw [h3]; grind
        subst hd; grind
      have h1 := V3_odd t he
      have h2 := Vn_pow 3 (3^(k+1)*t + d + p*q*a*f)
      rw [e2, h1.1, h1.2, h2.1, h2.2]
      refine ⟨by grind, by rw [hk]; grind, by omega⟩)
  obtain ⟨t0, _, h1, _⟩ := h
  exact ⟨_, by simpa using h1⟩

/-- c = 0, level k: c becomes different from 0 -/
theorem blockZ (k : Nat) : ∃ a q : G, (a = 1 ∨ a = -1) ∧ (3:G)^k = a - p^4*q ∧
    ∀ K' r', Fus k (p*q) K' r' → ∃ r, Fus k 0 (3+K') r := by
  obtain ⟨a, q, ha, h3⟩ := pow3 k
  refine ⟨a, q, ha, h3, fun K' r' hF => ?_⟩
  have hU : IsU (1:G) := by decide
  have hA : IsU a := by rcases ha with h|h <;> subst h <;> decide
  have h := glue (k := k) (c := 0) (J := 3) (j := 3) (i := 0) (q := 1) (r1 := 1)
    (g := -p) (x := r' + p) (Nat.zero_le _) (by grind) hF (.inl fun t => by
      have e2 : (3:G)^k*(1+p^3*t) + 0 = a + p^3*(3^k*t - p*q) := by
        have : (3:G)^k*(1+p^3*t) = 3^k + p^3*(3^k*t) := by grind
        rw [this]; grind
      have h1 := V3_odd t hU
      have h2 := V3_odd (3^k*t - p*q) hA
      rw [e2, h1.1, h1.2, h2.1, h2.2]
      refine ⟨by grind, ?_, by omega⟩
      have := p4
      have h4 : a = 3^k + p^4*q := by rw [h3]; grind
      rw [h4]; grind)
  obtain ⟨t0, _, h1, _⟩ := h
  exact ⟨_, by simpa using h1⟩

/-! ### Norms -/
theorem nsq_mul (a b : G) : nsq (a*b) = nsq a * nsq b := by simp [nsq]; grind
theorem nsq_nonneg (a : G) : 0 ≤ nsq a := by
  have h : ∀ x : Int, 0 ≤ x*x := fun x => by
    rcases Int.le_total 0 x with h|h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have := h a.re; have := h a.im; unfold nsq; omega
theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  have := nsq_nonneg ⟨x,0⟩; simpa [nsq] using this
theorem nsq_sub_le (a b : G) : nsq (a-b) ≤ 2*nsq a + 2*nsq b := by
  have h := nsq_nonneg (a+b)
  have : nsq (a-b) + nsq (a+b) = 2*nsq a + 2*nsq b := by simp [nsq]; grind
  omega
theorem nsq_eq_zero {a : G} (h : nsq a = 0) : a = 0 := by
  have h1 := sq_nonneg a.re; have h2 := sq_nonneg a.im
  unfold nsq at h
  have h3 : a.re*a.re = 0 := by omega
  have h4 : a.im*a.im = 0 := by omega
  have := Int.mul_eq_zero.1 h3; have := Int.mul_eq_zero.1 h4
  ext <;> simp <;> omega
/-- |z|² as a natural number -/
def nn (z : G) : Nat := (nsq z).toNat
theorem nn_cast (z : G) : (nn z : Int) = nsq z := Int.toNat_of_nonneg (nsq_nonneg z)
theorem nn_mul (a b : G) : nn (a*b) = nn a * nn b := by
  have := nsq_mul a b; rw [← nn_cast, ← nn_cast, ← nn_cast] at this; exact_mod_cast this
theorem nn_sub_le (a b : G) : nn (a-b) ≤ 2*nn a + 2*nn b := by
  have := nsq_sub_le a b; rw [← nn_cast, ← nn_cast, ← nn_cast] at this; omega
theorem nn_pos {a : G} (h : a ≠ 0) : 1 ≤ nn a := by
  rcases Nat.eq_zero_or_pos (nn a) with h0|h0
  · exact absurd (nsq_eq_zero (by rw [← nn_cast, h0]; rfl)) h
  · exact h0
theorem nn_U {e : G} (h : IsU e) : nn e = 1 := by
  rcases h with h|h|h|h <;> subst h <;> decide
theorem nn_pow (a : G) (n : Nat) : nn (a^n) = (nn a)^n := by
  induction n with
  | zero => show nn 1 = 1; decide
  | succ n ih => rw [show a^(n+1) = a^n*a from rfl, nn_mul, ih, Nat.pow_succ]
theorem nn_p : nn p = 2 := by decide
theorem nn_3 : nn 3 = 9 := by decide

theorem factor (z : G) (hz : z ≠ 0) : ∃ (M : Nat) (S : G), z = p^M*S ∧ ¬ Even S := by
  generalize hn : nn z = n
  induction n using Nat.strongRecOn generalizing z with
  | _ n ih =>
    by_cases h : Even z
    · obtain ⟨t, ht⟩ := (even_iff z).1 h
      have ht0 : t ≠ 0 := by rintro rfl; apply hz; rw [ht]; grind
      have h1 := nn_mul p t
      rw [← ht, nn_p, hn] at h1
      obtain ⟨M, S, h2, h3⟩ := ih (nn t) (by have := nn_pos ht0; omega) t ht0 rfl
      exact ⟨M+1, S, by rw [ht, h2]; grind, h3⟩
    · exact ⟨0, z, by grind, h⟩

theorem chooseU (S : G) (h : ¬ Even S) :
    ∃ e R, IsU e ∧ S = e + p*R ∧ 2*nn R + 1 ≤ nn S := by
  have main : ∀ e, IsU e → nsq (S - e) + 1 ≤ nsq S → ∃ e R, IsU e ∧ S = e + p*R ∧ 2*nn R + 1 ≤ nn S := by
    intro e he hb
    have hp : Even (S - e) := by
      unfold Even at *
      rcases he with h1|h1|h1|h1 <;> subst h1 <;> simp <;> omega
    obtain ⟨R, hR⟩ := (even_iff _).1 hp
    refine ⟨e, R, he, by rw [← hR]; grind, ?_⟩
    have h2 := nn_mul p R
    rw [nn_p, ← hR] at h2
    have h3 := nn_cast (S-e); have h4 := nn_cast S
    omega
  have hodd : S.re ≠ 0 ∨ S.im ≠ 0 := by unfold Even at h; omega
  have k1 : nsq (S - 1) = nsq S - 2*S.re + 1 := by simp [nsq]; grind
  have k2 : nsq (S - (-1)) = nsq S + 2*S.re + 1 := by simp [nsq]; grind
  have k3 : nsq (S - ⟨0,1⟩) = nsq S - 2*S.im + 1 := by simp [nsq]; grind
  have k4 : nsq (S - ⟨0,-1⟩) = nsq S + 2*S.im + 1 := by simp [nsq]; grind
  by_cases a1 : 1 ≤ S.re
  · exact main 1 (by decide) (by omega)
  by_cases a2 : S.re ≤ -1
  · exact main (-1) (by decide) (by omega)
  by_cases a3 : 1 ≤ S.im
  · exact main ⟨0,1⟩ (by decide) (by omega)
  · exact main ⟨0,-1⟩ (by decide) (by omega)

theorem nn_3du (d f : G) (hf : IsU f) : nn (3*d + f) ≤ 12*nn d + 4 := by
  have h1 := nn_cast (3*d+f); have h2 := nn_cast d
  have e1 := sq_nonneg (d.re-1); have e2 := sq_nonneg (d.re+1)
  have e3 := sq_nonneg (d.im-1); have e4 := sq_nonneg (d.im+1)
  have e5 := sq_nonneg d.re; have e6 := sq_nonneg d.im
  have : nsq (3*d+f) ≤ 12*nsq d + 4 := by
    rcases hf with h|h|h|h <;> subst h <;> simp [nsq] <;> grind
  omega

theorem aux1 (M : Nat) (e t : G) : p^(M+3)*e + p^(M+3+3)*t = p^(M+3)*(e + p^3*t) := by grind
theorem aux2 (M : Nat) (w f δ : G) : p^(M+3)*w + (f + p^3*δ) = f + p^3*(δ + p^M*w) := by grind
theorem aux3 (M : Nat) (w f δ : G) : 3*(δ + p^M*w) - p*f = (3*δ - p*f) + 3*(p^M*w) := by grind
theorem aux4 (M : Nat) (e t R : G) : p^2*(p^M*(e+p*R) + 3*(p^M*(e+p^3*t))) =
    p^(M+2)*(p*(p^2*(3*t - p*e) + R)) := by
  have h : p*(p^2*(3*t - p*e)) = 3*p^3*t - p^4*e := by grind
  have h2 : p*(p^2*(3*t - p*e) + R) = p*(p^2*(3*t - p*e)) + p*R := by grind
  rw [h2, h, p4]; grind
/-- one reduction round at level 0, d odd (reduction lemma) -/
theorem round_step (d : G) (hd : ¬ Even d) :
    ∃ N e R, 3 ≤ N ∧ IsU e ∧ 2^N*(2*nn R + 1) ≤ 12*nn d + 4 ∧
    ∀ t, Vn (N+1) (p^N*e + p^(N+3)*t) = p^2*(3*t - p*e) ∧
         Vn (N+1) (p^N*e + p^(N+3)*t + d) = p^2*(3*t - p*e) + R ∧
         od (N+1) (p^N*e + p^(N+3)*t) = 1 ∧ od (N+1) (p^N*e + p^(N+3)*t + d) = 1 := by
  obtain ⟨δ, hδ⟩ := odd_form d hd
  have hf := u_isU d
  generalize u d = f at *
  have h0 : 3*δ - p*f ≠ 0 := by
    intro h
    have h1 := congrArg G.re h; have h2 := congrArg G.im h
    rcases hf with h|h|h|h <;> subst h <;> simp at h1 h2 <;> omega
  obtain ⟨M, S, hS, hSo⟩ := factor _ h0
  obtain ⟨e, R, he, hR, hb⟩ := chooseU S hSo
  have h3d : 3*d + f = p^(M+3)*S := by
    have : p^(M+3)*S = p^3*(p^M*S) := by grind
    rw [this, ← hS, hδ, show 3*(f+p^3*δ)+f = 3*(p^3*δ) - (-4)*f by clear hS; grind, ← p4]; clear hS; grind
  refine ⟨M+3, e, R, by omega, he, ?_, fun t => ?_⟩
  · have h1 := nn_3du d f hf
    rw [h3d, nn_mul, nn_pow, nn_p] at h1
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb) h1
  have e1 : p^(M+3)*e + p^(M+3+3)*t = p^(M+3)*(e + p^3*t) := aux1 M e t
  have a1 := Vn_pow (M+3) (e + p^3*t)
  have a2 := V_odd t he
  have a3 := odd_not t he
  have e2 : p^(M+3)*(e + p^3*t) + d = f + p^3*(δ + p^M*(e+p^3*t)) := by
    have := aux2 M (e+p^3*t) f δ; rwa [← hδ] at this
  have b1 := V_odd (δ + p^M*(e+p^3*t)) hf
  have b2 := odd_not (δ + p^M*(e+p^3*t)) hf
  have e3 : p^2*(3*(δ + p^M*(e+p^3*t)) - p*f) = p^(M+2)*(p*(p^2*(3*t - p*e) + R)) := by
    rw [aux3, hS, hR]; exact aux4 M e t R
  have b3 := Vn_pow (M+2) (p*(p^2*(3*t - p*e) + R))
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Vn_add, a1.1]; exact a2
  · rw [show M+3+1 = 1+((M+2)+1) by omega, Vn_add, Vn_add]
    simp only [Vn_one, b1, e3, b3.1, V_even]
  · rw [od_add, a1.1, a1.2]; simp [od, a3]
  · rw [show M+3+1 = 1+((M+2)+1) by omega, od_add, od_add]
    simp only [Vn_one, od_one, b1, b2, e3, b3.1, b3.2, even_yes, if_true, if_false]

theorem num1 {N r D : Nat} (hN : 3 ≤ N) (h : 2^N*(2*r+1) ≤ 12*D+4) :
    2^(N+1)*r^10 ≤ D^10 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = 3+m := ⟨N-3, by omega⟩
  have h2 : 1 ≤ 2^m := Nat.one_le_two_pow
  have e : 2^(3+m) = 8*2^m := by rw [Nat.pow_add]
  have e' : 2^(3+m+1) = 16*2^m := by rw [Nat.pow_succ, e]; omega
  rw [e] at h; rw [e']
  generalize 2^m = X at *
  have h3 : 16*X*r ≤ 12*D := by
    have : 8*X*(2*r+1) = 16*X*r + 8*X := by grind
    omega
  have h4 := Nat.pow_le_pow_left h3 10
  have h5 : 16^9 ≤ (16*X)^9 := Nat.pow_le_pow_left (by omega) 9
  have h6 : (16*X*r)^10 = (16*X)^9*(16*X*r^10) := by grind
  have h7 : (12*D)^10 = 12^10*D^10 := by grind
  rw [h6, h7] at h4
  have h8 := Nat.mul_le_mul_right (16*X*r^10) h5
  have h9 : 12^10*D^10 ≤ 16^9*D^10 := Nat.mul_le_mul_right _ (by decide)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h8 (Nat.le_trans h4 h9)) (by decide)

/-- Level 0, with the explicit bound 2^K ≤ 2^7·|d|^20 -/
theorem level_zero (d : G) (hd0 : d ≠ 0) :
    ∃ K ρ, 3 ≤ K ∧ 2^K ≤ 2^7*(nn d)^10 ∧ Fus 0 d K (p^3*ρ) := by
  generalize hn : nn d = n
  induction n using Nat.strongRecOn generalizing d with
  | _ n ih =>
    have hpos := nn_pos hd0
    by_cases h : Even d
    · obtain ⟨d1, hd1⟩ := (even_iff d).1 h
      have ht0 : d1 ≠ 0 := by rintro rfl; apply hd0; rw [hd1]; grind
      have h1 := nn_mul p d1
      rw [← hd1, nn_p, hn] at h1
      obtain ⟨K, ρ, h2, h3, h4⟩ := ih (nn d1) (by have := nn_pos ht0; omega) d1 ht0 rfl
      obtain ⟨t0, s0, h5, h6⟩ := blockE h4
      obtain ⟨m, rfl⟩ : ∃ m, K = 3+m := ⟨K-3, by omega⟩
      refine ⟨1+(3+m), p*(ρ + p^m*s0), by omega, ?_, ?_⟩
      · rw [h1, Nat.pow_add, show (2*nn d1)^10 = 2^10*(nn d1)^10 by grind]
        have := Nat.zero_le ((nn d1)^10)
        omega
      · rw [hd1, show p^3*(p*(ρ+p^m*s0)) = p*t0 by rw [h6]; grind]; exact h5
    · obtain ⟨N, e, R, hN, he, hb, hs⟩ := round_step d h
      rw [hn] at hb
      obtain ⟨m, rfl⟩ : ∃ m, N = 3+m := ⟨N-3, by omega⟩
      by_cases hR : R = 0
      · subst hR
        refine ⟨3+m+3, p^m*e, by omega, ?_, 3+m+1, fun t => ?_⟩
        · have h7 : nn (0:G) = 0 := by decide
          rw [h7] at hb
          have h8 : n^1 ≤ n^10 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.pow_one] at h8
          rw [Nat.pow_add 2 (3+m) 3]
          omega
        · obtain ⟨a, b, c, g⟩ := hs t
          have e1 : p^3*(p^m*e) = p^(3+m)*e := by grind
          have e2 : ∀ x : G, 3^0*x + d = x + d := fun x => by grind
          rw [e1, e2, a, b, c, g]
          exact ⟨by grind, by omega⟩
      · have hr1 := nn_pos hR
        have hlt : nn R < n := by
          have h2 : 1 ≤ 2^m := Nat.one_le_two_pow
          have e : 2^(3+m) = 8*2^m := by rw [Nat.pow_add]
          have : 8*(2*nn R+1) ≤ 2^(3+m)*(2*nn R+1) := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨K, ρ, h2, h3, h4⟩ := ih (nn R) hlt R hR rfl
        have hg := glue (k := 0) (c := d) (J := 3+m+3) (j := 3+m+1) (i := 2) (q := 1)
          (r1 := p^(3+m)*e) (g := -(p^3*e)) (x := p*ρ + p*e) (by omega) (by grind) h4
          (.inl fun t => by
            obtain ⟨a, b, c, g⟩ := hs t
            have e2 : ∀ x : G, 3^0*x + d = x + d := fun x => by grind
            rw [e2, a, b, c, g]
            exact ⟨by grind, by grind, by omega⟩)
        obtain ⟨t0, _, h5, _⟩ := hg
        refine ⟨3+m+3+(K-2), p^m*e + p^(m+3)*t0, by omega, ?_, ?_⟩
        · have := num1 hN hb
          rw [show 3+m+3+(K-2) = (3+m+1)+K by omega, Nat.pow_add]
          have h9 := Nat.mul_le_mul_left (2^(3+m+1)) h3
          have h10 : 2^(3+m+1)*(2^7*nn R^10) = 2^7*(2^(3+m+1)*nn R^10) := by grind
          omega
        · rw [show p^3*(p^m*e + p^(m+3)*t0) = p^(3+m)*e + p^(3+m+3)*t0 by grind]; exact h5

/-! ### All levels -/
def Q (k B : Nat) : Nat := 7 + 10*B + k*(B+6)

theorem log_bound {K n B : Nat} (h : 2^K ≤ 2^7*n^10) (hn : n ≤ 2^B) : K ≤ 7 + 10*B := by
  have h1 := Nat.pow_le_pow_left hn 10
  have h2 : (2^B)^10 = 2^(10*B) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have h3 : 2^K ≤ 2^(7+10*B) := by rw [Nat.pow_add, ← h2]; omega
  exact (Nat.pow_le_pow_iff_right (by omega)).1 h3

/-- from every pair (v, 3^k v + c), with no pending digits, merging is reached -/
theorem clean_state (B k : Nat) (hk : 9^k ≤ 2^B) (c : G) (hc : nn c ≤ 2^B) :
    ∃ K r, K ≤ Q k B ∧ Fus k c K r := by
  induction k generalizing c with
  | zero =>
    by_cases h : c = 0
    · subst h
      refine ⟨0, 0, by omega, 0, fun t => ⟨?_, ?_⟩⟩
      · simp only [Vn]; grind
      · simp [od]
    · obtain ⟨K, ρ, _, h2, h3⟩ := level_zero c h
      exact ⟨K, _, by have := log_bound h2 hc; unfold Q; omega, h3⟩
  | succ k ih =>
    have hk' : 9*9^k ≤ 2^B := by rw [Nat.pow_succ] at hk; omega
    have ih := fun c hc => ih (by omega) c hc
    have hodd : ∀ c, ¬ Even c → nn c ≤ 2^B → ∃ K r, K ≤ 3 + Q k B ∧ Fus (k+1) c K r := by
      intro c ho h1
      obtain ⟨e, c', he, hc', hF⟩ := blockO (k := k) ho
      have h5 := nn_sub_le c (3^k*e)
      rw [← hc', nn_mul, nn_mul, nn_pow, nn_pow, nn_p, nn_3, nn_U he] at h5
      obtain ⟨K', r', h7, h8⟩ := ih c' (by omega)
      obtain ⟨r, h9⟩ := hF K' r' h8
      exact ⟨_, r, by omega, h9⟩
    have main : ∀ b, b ≤ B → ∀ c, c ≠ 0 → nn c ≤ 2^b →
        ∃ K r, K ≤ b + 3 + Q k B ∧ Fus (k+1) c K r := by
      intro b
      induction b with
      | zero =>
        intro _ c h0 h1
        have ho : ¬ Even c := by
          intro h
          obtain ⟨c1, h2⟩ := (even_iff c).1 h
          have h3 : c1 ≠ 0 := by rintro rfl; apply h0; rw [h2]; grind
          have h4 := nn_mul p c1
          rw [← h2, nn_p] at h4
          have := nn_pos h3; omega
        have h6 : 1 ≤ 2^B := Nat.one_le_two_pow
        obtain ⟨K, r, h7, h8⟩ := hodd c ho (by omega)
        exact ⟨K, r, by omega, h8⟩
      | succ b ihb =>
        intro hb c h0 h1
        by_cases h : Even c
        · obtain ⟨c1, h2⟩ := (even_iff c).1 h
          have h3 : c1 ≠ 0 := by rintro rfl; apply h0; rw [h2]; grind
          have h4 := nn_mul p c1
          rw [← h2, nn_p] at h4
          obtain ⟨K, r, h7, h8⟩ := ihb (by omega) c1 h3 (by rw [Nat.pow_succ] at h1; omega)
          obtain ⟨t0, _, h9, _⟩ := blockE h8
          exact ⟨1+K, p*t0, by omega, by rw [h2]; exact h9⟩
        · obtain ⟨K, r, h7, h8⟩ := hodd c h (Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hb))
          exact ⟨K, r, by omega, h8⟩
    have hQ : Q (k+1) B = Q k B + B + 6 := by unfold Q; grind
    by_cases h : c = 0
    · subst h
      obtain ⟨a, q, ha, h3, hF⟩ := blockZ (k+1)
      have hA : IsU a := by rcases ha with h|h <;> subst h <;> decide
      have h4 : 4*q = 3^(k+1) - a := by rw [h3, p4]; grind
      have h5 := nn_sub_le (3^(k+1)) a
      have n4 : nn 4 = 16 := by decide
      rw [← h4, nn_mul, nn_pow, nn_3, nn_U hA, n4, Nat.pow_succ] at h5
      have h6 : p*q ≠ 0 := by
        intro h
        have hq : q = 0 := p_cancel (a := q) (b := 0) (by rw [h]; grind)
        have h7 : (3:G)^(k+1) = a := by rw [h3, hq]; grind
        have h8 := congrArg nn h7
        rw [nn_pow, nn_3, nn_U hA, Nat.pow_succ] at h8
        omega
      have h1 : 1 ≤ 9^k := Nat.one_le_pow _ _ (by omega)
      obtain ⟨K, r, h7, h8⟩ := main B (Nat.le_refl _) (p*q) h6 (by rw [nn_mul, nn_p]; omega)
      obtain ⟨r2, h9⟩ := hF K r h8
      exact ⟨_, r2, by omega, h9⟩
    · obtain ⟨K, r, h7, h8⟩ := main B (Nat.le_refl _) c h hc
      exact ⟨K, r, by omega, h8⟩

/-! ### Digits already read -/
/-- From every pair (v, 3^k v + c), whatever the first j digits r of v are, one can go on until
    merging, reading K digits in all. -/
def Abs (k : Nat) (c : G) (j : Nat) (r : G) (L : Nat) : Prop :=
  ∃ K r' x, j ≤ K ∧ K ≤ L ∧ r' = r + p^j*x ∧ Fus k c K r'

/-- form of V on a class with i+3 known digits -/
theorem V_class (i : Nat) (r : G) : ∃ g q, (q = 0 ∨ q = 1) ∧
    (∀ t, V (r + p^(i+3)*t) = g + p^(i+2)*(3^q*t) ∧ (if Even (r + p^(i+3)*t) then 0 else 1) = q) ∧
    (q = 0 → r = p*g) ∧ (q = 1 → ∃ e, IsU e ∧ p*g = 3*r + e ∧ ∃ h, g = p^2*h) := by
  by_cases h : Even r
  · obtain ⟨g, hg⟩ := (even_iff r).1 h
    refine ⟨g, 0, .inl rfl, fun t => ?_, fun _ => hg, by omega⟩
    have : r + p^(i+3)*t = p*(g + p^(i+2)*t) := by rw [hg]; grind
    rw [this]; simp only [V_even, even_yes, if_true]
    exact ⟨by grind, trivial⟩
  · obtain ⟨g, hg⟩ := odd_form r h
    have hu := u_isU r
    generalize u r = e at *
    refine ⟨p^2*(3*g - p*e), 1, .inr rfl, fun t => ?_, by omega, fun _ => ⟨e, hu, ?_, _, rfl⟩⟩
    · have : r + p^(i+3)*t = e + p^3*(g + p^i*t) := by rw [hg]; grind
      rw [this]; simp only [V_odd _ hu, odd_not _ hu, if_false]
      exact ⟨by grind, trivial⟩
    · have := p4; rw [hg]; grind

/-- size bound after one step -/
theorem size_bound {k B : Nat} {c c' x y : G} (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B)
    (hx : nn x ≤ 1) (hy : nn y ≤ 9^k) (h : p*c' = 3*c + x + y ∨ p*c' = c + x + y) :
    nn c' ≤ 2^(B+5) := by
  have h1 : ∀ a b : G, nn (a+b) ≤ 2*nn a + 2*nn b := fun a b => by
    have := nn_sub_le a (-b)
    have e : nn (-b) = nn b := by simp [nn, nsq, Int.neg_mul_neg]
    rw [e, show a - -b = a + b by grind] at this; exact this
  have h2 := h1 (3*c+x) y; have h3 := h1 (3*c) x
  have h4 := h1 (c+x) y; have h5 := h1 c x
  rw [nn_mul, nn_3] at h3
  have h0 : 1 ≤ 2^B := Nat.one_le_two_pow
  rw [Nat.pow_add]
  rcases h with h|h <;> have h6 := congrArg nn h <;> rw [nn_mul, nn_p] at h6 <;> omega

theorem nn_neg (a : G) : nn (-a) = nn a := by simp [nn, nsq, Int.neg_mul_neg]
theorem pow9_mono {a b B : Nat} (h : a ≤ b) (hb : 9^b ≤ 2^B) : 9^a ≤ 2^B :=
  Nat.le_trans (Nat.pow_le_pow_right (by omega) h) hb
theorem Q_mono {k k' B B' : Nat} (h : k ≤ k') (h' : B ≤ B') : Q k B ≤ Q k' B' := by
  unfold Q; have := Nat.mul_le_mul h (Nat.add_le_add_right h' 6); omega
theorem Abs.mono {k c j r L L'} (h : Abs k c j r L) (hl : L ≤ L') : Abs k c j r L' := by
  obtain ⟨K, r', x, h1, h2, h3⟩ := h; exact ⟨K, r', x, h1, by omega, h3⟩

/-- One V step when at least 3 digits are known: i+2 stay known. The new pair (r', 3^k' r' + c')
    is the pair (V v, V w), possibly swapped. -/
theorem known_step {k B i : Nat} {c r : G} (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B) :
    ∃ k' c' r', k' ≤ k+1 ∧ nn c' ≤ 2^(B+5) ∧
      ((r' = V r ∧ 3^k'*r' + c' = V (3^k*r + c)) ∨ (r' = V (3^k*r + c) ∧ 3^k'*r' + c' = V r)) ∧
      ∀ L, Abs k' c' (i+2) r' L → Abs k c (i+3) r (L+1) := by
  obtain ⟨g, q, hq, hv, g0, g1⟩ := V_class i r
  obtain ⟨h, q', hq', hw, h0, h1⟩ := V_class i (3^k*r + c)
  have hw' : ∀ t, 3^k*(r + p^(i+3)*t) + c = (3^k*r + c) + p^(i+3)*(3^k*t) := fun t => by grind
  have hg : V r = g := by have := (hv 0).1; rwa [show r + p^(i+3)*0 = r by grind, show g + p^(i+2)*(3^q*0) = g by grind] at this
  have hh : V (3^k*r+c) = h := by
    have := (hw 0).1
    rwa [show 3^k*r + c + p^(i+3)*0 = 3^k*r+c by grind, show h + p^(i+2)*(3^q'*0) = h by grind] at this
  have fine : ∀ {k' c' r'}, (∀ K' x, i+2 ≤ K' → Fus k' c' K' (r' + p^(i+2)*x) →
      ∃ t0 s0, Fus k c (i+3+(K'-(i+2))) (r + p^(i+3)*t0) ∧ s0 = (0:G)) →
      ∀ L, Abs k' c' (i+2) r' L → Abs k c (i+3) r (L+1) := by
    intro k' c' r' H L ⟨K', r2, x, a1, a2, a3, a4⟩
    subst a3
    obtain ⟨t0, _, b1, _⟩ := H K' x a1 a4
    exact ⟨_, _, t0, by omega, by omega, rfl, b1⟩
  have n0 : nn 0 ≤ 1 := by decide
  have n0k : nn 0 ≤ 9^k := Nat.zero_le _
  by_cases hsw : k = 0 ∧ q = 1 ∧ q' = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hsw
    refine ⟨1, g - 3*h, h, by omega, ?_, .inr ⟨hh.symm, by rw [hg]; grind⟩, ?_⟩
    · obtain ⟨e, he, h2, _⟩ := g1 rfl
      have h3 := h0 rfl
      rw [← nn_neg]
      refine size_bound (x := -e) (y := 0) hk hc (by rw [nn_neg, nn_U he]; omega) n0k (.inl ?_)
      have : p*(-(g-3*h)) = 3*(p*h) - p*g := by grind
      rw [this, h2, ← h3]; grind
    · refine fine fun K' x hK hF => ?_
      obtain ⟨t0, _, b, _⟩ := glue (k := 0) (c := c) (J := i+3) (j := 1) (i := i+2) (q := 0) (r1 := r)
        (g := h) (x := x) hK rfl hF (.inr fun t => by
          have a1 := hv t; have a2 := hw (3^0*t)
          rw [hw', Vn_one, Vn_one, od_one, od_one, a1.1, a1.2, a2.1, a2.2]
          exact ⟨by grind, by grind, by omega⟩)
      exact ⟨t0, 0, b, rfl⟩
  · obtain ⟨k', hk'⟩ : ∃ k', k' + q = k + q' := ⟨k + q' - q, by omega⟩
    have hpow : (3:G)^k'*3^q = 3^k*3^q' := by
      have : (3:G)^(k'+q) = 3^(k+q') := by rw [hk']
      grind
    refine ⟨k', h - 3^k'*g, g, by omega, ?_, .inl ⟨hg.symm, by rw [hh]; grind⟩, ?_⟩
    · have e0 : p*(h - 3^k'*g) = p*h - 3^k'*(p*g) := by grind
      rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
      · obtain rfl : k' = k := by omega
        refine size_bound (x := 0) (y := 0) hk hc n0 n0k (.inr ?_)
        rw [e0, ← h0 rfl, ← g0 rfl]; grind
      · obtain rfl : k' = k+1 := by omega
        obtain ⟨e, he, h2, _⟩ := h1 rfl
        refine size_bound (x := e) (y := 0) hk hc (by rw [nn_U he]; omega) n0k (.inl ?_)
        rw [e0, h2, ← g0 rfl]; grind
      · obtain ⟨e, he, h2, _⟩ := g1 rfl
        refine size_bound (x := 0) (y := -(3^k'*e)) hk hc n0 ?_ (.inr ?_)
        · rw [nn_neg, nn_mul, nn_pow, nn_3, nn_U he, Nat.mul_one]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        · obtain rfl : k = k'+1 := by omega
          rw [e0, h2, ← h0 rfl]; grind
      · obtain rfl : k' = k := by omega
        obtain ⟨e, he, h2, _⟩ := g1 rfl
        obtain ⟨f, hf, h3, _⟩ := h1 rfl
        refine size_bound (x := f) (y := -(3^k'*e)) hk hc (by rw [nn_U hf]; omega) ?_ (.inl ?_)
        · rw [nn_neg, nn_mul, nn_pow, nn_3, nn_U he, Nat.mul_one]; exact Nat.le_refl _
        · rw [e0, h2, h3]; grind
    · refine fine fun K' x hK hF => ?_
      obtain ⟨t0, _, b, _⟩ := glue (k := k) (c := c) (J := i+3) (j := 1) (i := i+2) (q := q) (r1 := r)
        (g := g) (x := x) hK rfl hF (.inl fun t => by
          have a1 := hv t; have a2 := hw (3^k*t)
          rw [hw', Vn_one, Vn_one, od_one, od_one, a1.1, a1.2, a2.1, a2.2]
          refine ⟨rfl, ?_, by omega⟩
          have : 3^k'*(g + p^(i+2)*(3^q*t)) = 3^k'*g + p^(i+2)*((3^k'*3^q)*t) := by grind
          rw [this, hpow]; grind)
      exact ⟨t0, 0, b, rfl⟩

theorem even_cases (z : G) : (∃ a, z = p*a) ∨ (¬ Even z ∧ ∃ a, V z = p^2*a) := by
  by_cases h : Even z
  · exact .inl ((even_iff z).1 h)
  · obtain ⟨g, hg⟩ := odd_form z h
    exact .inr ⟨h, _, by rw [hg]; exact V_odd g (u_isU z)⟩

/-- choice of the third digit (y), then one step -/
theorem known_step2 {k B : Nat} {c r : G} (y : G) (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B) (P : G → G → Prop)
    (hP : ∀ a b, P a b → P b a)
    (h : P (V (r + p^2*y)) (V (3^k*r + c + p^2*(3^k*y)))) :
    ∃ k' c' r', k' ≤ k+1 ∧ nn c' ≤ 2^(B+5) ∧ P r' (3^k'*r' + c') ∧
      ∀ L, Abs k' c' 2 r' L → Abs k c 2 r (L+1) := by
  obtain ⟨k', c', r', h1, h2, h3, h4⟩ := known_step (i := 0) (r := r + p^2*y) hk hc
  rw [show 3^k*(r+p^2*y) + c = 3^k*r + c + p^2*(3^k*y) by grind] at h3
  refine ⟨k', c', r', h1, h2, ?_, fun L hL => ?_⟩
  · rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b, a]; exact h
    · rw [b, a]; exact hP _ _ h
  · obtain ⟨K, r2, x, a1, a2, a3, a4⟩ := h4 L hL
    exact ⟨K, r2, y + p*x, by omega, a2, by rw [a3]; grind, a4⟩

theorem k9 {k k' B : Nat} (h : k' ≤ k+1) (hk : 9^k ≤ 2^B) : 9^k' ≤ 2^(B+5) := by
  refine pow9_mono h ?_
  rw [Nat.pow_succ, Nat.pow_add]; omega

theorem case2 {k B : Nat} {c r : G} (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B)
    (h : (∃ a, r = p^2*a) ∧ ∃ b, 3^k*r + c = p^2*b) : Abs k c 2 r (2 + Q k B) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  have hc2 : c = p^2*(b - 3^k*a) := by
    have : p^2*(b - 3^k*a) = p^2*b - 3^k*(p^2*a) := by grind
    rw [this, ← hb, ← ha]; grind
  generalize b - 3^k*a = c2 at hc2
  have hs : nn c2 ≤ 2^B := by
    have := nn_mul (p^2) c2
    rw [← hc2, nn_pow, nn_p] at this; omega
  obtain ⟨K, r', h1, h2⟩ := clean_state B k hk c2 hs
  obtain ⟨t0, _, h3, _⟩ := glue (k := k) (c := c) (J := 2) (j := 2) (i := 0) (q := 0) (r1 := 0)
    (g := 0) (x := r') (Nat.zero_le _) (by grind) h2 (.inl fun t => by
      have e1 : (0:G) + p^2*t = p^2*t := by grind
      have e2 : 3^k*(p^2*t) + c = p^2*(3^k*t + c2) := by rw [hc2]; grind
      have a1 := Vn_pow 2 t; have a2 := Vn_pow 2 (3^k*t + c2)
      rw [e1, e2, a1.1, a1.2, a2.1, a2.2]
      exact ⟨by grind, by grind, by omega⟩)
  exact ⟨_, _, t0 - a, by omega, by omega, by rw [ha]; grind, h3⟩

/-- a digit that can always be completed: 1 + 3^k is even -/
theorem complete_digit (k : Nat) (a : G) : ∃ b, a + 3^k*a = p*b := by
  obtain ⟨e, q, he, h⟩ := pow3 k
  rcases he with rfl | rfl
  · refine ⟨-(p^3*a) + -(p^3*q*a) - p*(p*(p*a))*0 + (1 + p^4 - p^4)*0 + ((⟨1,-1⟩:G) + p^3)*a, ?_⟩
    have h2 : p*(⟨1,-1⟩:G) = 2 := by decide
    rw [h]; grind
  · exact ⟨-(p^3*q*a), by rw [h]; grind⟩

def Mixed (r w : G) : Prop := (¬ Even r ∧ ∃ a, w = p^2*a) ∨ (¬ Even w ∧ ∃ a, r = p^2*a)

theorem case1 {k B : Nat} {c r : G} (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B)
    (h : Mixed r (3^k*r + c)) : Abs k c 2 r (3 + Q (k+1) (B+5)) := by
  have odd2 : ∀ z y : G, ¬ Even z → ∃ a, V (z + p^2*y) = p^2*a := by
    intro z y hz
    rcases even_cases (z + p^2*y) with ⟨a, ha⟩ | ⟨_, h⟩
    · exact absurd ((even_iff z).2 ⟨a - p*y, by
        have : p*(a - p*y) = p*a - p^2*y := by grind
        rw [this, ← ha]; grind⟩) hz
    · exact h
  have fin : ∀ y, (∃ a, V (r + p^2*y) = p^2*a) ∧ (∃ b, V (3^k*r + c + p^2*(3^k*y)) = p^2*b) →
      Abs k c 2 r (3 + Q (k+1) (B+5)) := by
    intro y hy
    obtain ⟨k', c', r', h1, h2, h3, h4⟩ := known_step2 y hk hc
      (fun a b => (∃ x, a = p^2*x) ∧ ∃ x, b = p^2*x) (fun a b h => ⟨h.2, h.1⟩) hy
    refine (h4 _ (case2 (k9 h1 hk) h2 h3)).mono ?_
    have := Q_mono h1 (Nat.le_refl (B+5)); omega
  rcases h with ⟨h1, a, ha⟩ | ⟨h1, a, ha⟩
  · refine fin a ⟨odd2 _ _ h1, ?_⟩
    obtain ⟨b, hb⟩ := complete_digit k a
    refine ⟨b, ?_⟩
    rw [ha, show p^2*a + p^2*(3^k*a) = p*(p*(a + 3^k*a)) by grind, V_even, hb]; grind
  · refine fin a ⟨⟨(⟨1,-1⟩:G)*a, ?_⟩, odd2 _ _ h1⟩
    have h2 : (2:G) = p*(⟨1,-1⟩:G) := by decide
    rw [ha, show p^2*a + p^2*a = p*(p*(2*a)) by grind, V_even, h2]; grind

theorem case0 {k B : Nat} {c r : G} (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B)
    (h : ¬ Even r ∨ ¬ Even (3^k*r + c)) : Abs k c 2 r (4 + Q (k+2) (B+10)) := by
  have z1 : r + p^2*0 = r := by grind
  have z2 : 3^k*r + c + p^2*(3^k*0) = 3^k*r + c := by grind
  have two : (∃ a, V r = p^2*a) ∧ (∃ b, V (3^k*r + c) = p^2*b) → Abs k c 2 r (4 + Q (k+2) (B+10)) := by
    intro hy
    obtain ⟨k', c', r', h1, h2, h3, h4⟩ := known_step2 0 hk hc
      (fun a b => (∃ x, a = p^2*x) ∧ ∃ x, b = p^2*x) (fun a b h => ⟨h.2, h.1⟩) (by rw [z1, z2]; exact hy)
    refine (h4 _ (case2 (k9 h1 hk) h2 h3)).mono ?_
    have := Q_mono (show k' ≤ k+2 by omega) (show B+5 ≤ B+10 by omega); omega
  have one : Mixed (V r) (V (3^k*r + c)) → Abs k c 2 r (4 + Q (k+2) (B+10)) := by
    intro hy
    obtain ⟨k', c', r', h1, h2, h3, h4⟩ := known_step2 0 hk hc Mixed (fun a b h => h.symm)
      (by rw [z1, z2]; exact hy)
    refine (h4 _ (case1 (k9 h1 hk) h2 h3)).mono ?_
    have := Q_mono (show k'+1 ≤ k+2 by omega) (show B+5+5 ≤ B+10 by omega); omega
  rcases even_cases r with ⟨a, ha⟩ | ⟨h1, h1'⟩ <;> rcases even_cases (3^k*r + c) with ⟨b, hb⟩ | ⟨h2, h2'⟩
  · exact absurd h (by rw [hb, ha]; simp [even_yes])
  · by_cases hp : Even a
    · obtain ⟨a', rfl⟩ := (even_iff a).1 hp
      refine (case1 hk hc (.inr ⟨h2, a', by rw [ha]; grind⟩)).mono ?_
      have := Q_mono (show k+1 ≤ k+2 by omega) (show B+5 ≤ B+10 by omega); omega
    · exact one (.inl ⟨by rw [ha, V_even]; exact hp, h2'⟩)
  · by_cases hp : Even b
    · obtain ⟨b', rfl⟩ := (even_iff b).1 hp
      refine (case1 hk hc (.inl ⟨h1, b', by rw [hb]; grind⟩)).mono ?_
      have := Q_mono (show k+1 ≤ k+2 by omega) (show B+5 ≤ B+10 by omega); omega
    · exact one (.inr ⟨by rw [hb, V_even]; exact hp, h1'⟩)
  · exact two ⟨h1', h2'⟩

/-- any two known digits -/
theorem two_digits {k B : Nat} {c : G} (r : G) (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B) :
    Abs k c 2 r (5 + Q (k+3) (B+15)) := by
  by_cases h : ¬ Even r ∨ ¬ Even (3^k*r + c)
  · refine (case0 hk hc h).mono ?_
    have := Q_mono (show k+2 ≤ k+3 by omega) (show B+10 ≤ B+15 by omega); omega
  · have h1 : Even r := Decidable.byContradiction fun x => h (.inl x)
    have h2 : Even (3^k*r + c) := Decidable.byContradiction fun x => h (.inr x)
    obtain ⟨a, ha⟩ := (even_iff _).1 h1
    obtain ⟨b, hb⟩ := (even_iff _).1 h2
    by_cases h3 : Even a ∧ Even b
    · obtain ⟨a', rfl⟩ := (even_iff _).1 h3.1
      obtain ⟨b', rfl⟩ := (even_iff _).1 h3.2
      refine (case2 hk hc ⟨⟨a', by rw [ha]; grind⟩, b', by rw [hb]; grind⟩).mono ?_
      have := Q_mono (show k ≤ k+3 by omega) (show B ≤ B+15 by omega); omega
    · obtain ⟨k', c', r', g1, g2, g3, g4⟩ := known_step2 0 hk hc (fun a b => ¬ Even a ∨ ¬ Even b)
        (fun a b h => h.symm) (by
          rw [show r + p^2*0 = p*a by rw [ha]; grind,
            show 3^k*r + c + p^2*(3^k*0) = p*b by rw [hb]; grind, V_even, V_even]
          exact Decidable.not_and_iff_or_not.1 h3)
      refine (g4 _ (case0 (k9 g1 hk) g2 g3)).mono ?_
      have := Q_mono (show k'+2 ≤ k+3 by omega) (show B+5+10 ≤ B+15 by omega); omega

/-- any j+2 known digits -/
theorem digits (j : Nat) {k B : Nat} {c : G} (r : G) (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B) :
    Abs k c (j+2) r (j + 5 + Q (k+j+3) (B+5*j+15)) := by
  induction j generalizing k B c r with
  | zero => exact (two_digits r hk hc).mono (by simp)
  | succ j ih =>
    obtain ⟨k', c', r', h1, h2, _, h4⟩ := known_step (i := j) (r := r) hk hc
    refine (h4 _ (ih r' (k9 h1 hk) h2)).mono ?_
    have := Q_mono (show k'+j+3 ≤ k+(j+1)+3 by omega) (show B+5+5*j+15 ≤ B+5*(j+1)+15 by omega)
    omega

/-! ## Theorem 7 -/

/-- **Theorem 7 (a).** For every distance d ≠ 0 there is a class r modulo π^K such that, for every z in
    the class, z and z + d merge: same number n of T steps, same number of divisions.
    K ≤ 7 + 20·log₂|d|, written as 2^K ≤ 2^7·(|d|²)^10. -/
theorem theorem7a (d : G) (hd : d ≠ 0) :
    ∃ (K : Nat) (r : G), 2^K ≤ 2^7*(nn d)^10 ∧
      ∀ t : G, ∃ n, Tn n (r + p^K*t) = Tn n (r + p^K*t + d) ∧
        dv n (r + p^K*t) = dv n (r + p^K*t + d) := by
  obtain ⟨K, ρ, _, h1, N, h2⟩ := level_zero d hd
  refine ⟨K, p^3*ρ, h1, fun t => ?_⟩
  obtain ⟨a, b⟩ := h2 t
  have e : ∀ x : G, 3^0*x + d = x + d := fun x => by grind
  rw [e] at a b
  have h3 := Vn_Tn N (p^3*ρ + p^K*t)
  have h4 := Vn_Tn N (p^3*ρ + p^K*t + d)
  refine ⟨N + od N (p^3*ρ + p^K*t), ?_, ?_⟩
  · rw [← h3.1, a, h4.1, b, Nat.zero_add]
  · rw [h3.2, b, Nat.zero_add, h4.2]

/-- **Theorem 7 (b).** For every level k, every c and every choice r of the first j ≤ 2 digits of v (the
    pending digits), the next digits can be chosen so that v and 3^k v + c merge: after N divisions they
    coincide, and the first orbit has made k more 3z+u steps than the other one (so the powers of 3
    balance). B is any exponent with |c|² ≤ 2^B and 9^k ≤ 2^B. -/
theorem theorem7b (k B : Nat) (c : G) (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B)
    (j : Nat) (hj : j ≤ 2) (r : G) :
    ∃ (K : Nat) (r' x : G), j ≤ K ∧ K ≤ 162 + 10*B + (k+3)*(B+21) ∧ r' = r + p^j*x ∧
      ∃ N, ∀ t : G, Vn N (r' + p^K*t) = Vn N (3^k*(r' + p^K*t) + c) ∧
        od N (r' + p^K*t) = k + od N (3^k*(r' + p^K*t) + c) := by
  obtain ⟨K, r', x, h1, h2, h3, h4⟩ := two_digits r hk hc
  refine ⟨K, r', p^(2-j)*x, by omega, by unfold Q at h2; rw [show B+15+6 = B+21 by omega] at h2; omega, ?_, h4⟩
  have : p^2 = p^j*p^(2-j) := by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals decide
  rw [h3, this]; grind

/-- **Theorem 7 (b), strong form.** The same with any number of digits already fixed: the starting points
    that lead to merging are dense, from every pair. -/
theorem theorem7b_dense (k : Nat) (c : G) (j : Nat) (r : G) :
    ∃ (K : Nat) (r' x : G), r' = r + p^j*x ∧
      ∃ N, ∀ t : G, Vn N (r' + p^K*t) = Vn N (3^k*(r' + p^K*t) + c) ∧
        od N (r' + p^K*t) = k + od N (3^k*(r' + p^K*t) + c) := by
  have h9 : 9^k ≤ 2^(4*k + nn c) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hc : nn c ≤ 2^(4*k + nn c) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨K, r', x, _, _, h3, h4⟩ := digits j r h9 hc
  exact ⟨K, r', p^2*x, by rw [h3]; grind, h4⟩

/-! Checks of the definition on the examples in the working notes -/
example : Tn 3 ⟨9,12⟩ = ⟨18,-14⟩ ∧ Tn 3 ⟨10,12⟩ = ⟨18,-14⟩ := by decide
example : u ⟨1,0⟩ = 1 ∧ u ⟨3,0⟩ = -1 ∧ u ⟨0,1⟩ = ⟨0,1⟩ := by decide
end G

namespace G
/-- v(z) = n: z is p^n times an odd number -/
def Val (n : Nat) (z : G) : Prop := ∃ s, z = p^n*s ∧ ¬ Even s
/-- v(z) ≥ n (z = 0 included) -/
def ValGe (n : Nat) (z : G) : Prop := ∃ s, z = p^n*s

theorem odd_mul {a b : G} (ha : ¬ Even a) (hb : ¬ Even b) : ¬ Even (a*b) := by
  obtain ⟨s, hs⟩ := odd_form a ha; obtain ⟨t, ht⟩ := odd_form b hb
  have hu := u_isU a; have hw := u_isU b
  generalize u a = e at *; generalize u b = f at *
  have h : IsU (e*f) := by
    rcases hu with h|h|h|h <;> rcases hw with h'|h'|h'|h' <;> subst h <;> subst h' <;> decide
  rw [show a*b = e*f + p^3*(e*t + f*s + p^3*(s*t)) by rw [hs, ht]; grind]
  exact odd_not _ h
theorem odd_U {e : G} (h : IsU e) : ¬ Even e := by rcases h with h|h|h|h <;> subst h <;> decide
theorem odd_3 : ¬ Even (3:G) := by decide
theorem odd_add {a : G} (h : ¬ Even a) (t : G) : ¬ Even (a + p*t) := by
  unfold Even at *; simp; omega

/-- ordinary integers inside G -/
def R (n : Int) : G := ⟨n, 0⟩
theorem R3 (k : Nat) : (3:G)^k = R (3^k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show (3:G)^(k+1) = 3^k*3 from rfl, ih]; ext <;> simp [R, Int.pow_succ]
theorem R1 (k : Nat) : (-1:G)^k = R ((-1)^k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show (-1:G)^(k+1) = (-1)^k*(-1) from rfl, ih]; ext <;> simp [R, Int.pow_succ]
theorem R_sub (a b : Int) : R a - R b = R (a-b) := by ext <;> simp [R]
theorem R_add (a b : Int) : R a + R b = R (a+b) := by ext <;> simp [R]
/-- 2^a times an odd number has v = 2a -/
theorem Val_R (a : Nat) (o : Int) (ho : o % 2 = 1) : Val (2*a) (R (2^a*o)) := by
  induction a with
  | zero => exact ⟨R o, by rw [Int.pow_zero, Int.one_mul]; grind, by unfold Even R; simp; omega⟩
  | succ a ih =>
    obtain ⟨s, h1, h2⟩ := ih
    refine ⟨(⟨0,-1⟩:G)*s, ?_, odd_mul (by decide) h2⟩
    have h3 : R (2^(a+1)*o) = p^2*⟨0,-1⟩*R (2^a*o) := by
      rw [show p^2*(⟨0,-1⟩:G) = 2 by decide]; ext <;> simp [R, Int.pow_succ]; grind
    rw [h3, h1]; generalize (⟨0,-1⟩:G) = w; grind

theorem mod9 (m : Nat) : (9:Int)^(2*m+1) % 16 = 9 := by
  induction m with
  | zero => decide
  | succ m ih => rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega, Int.pow_succ, Int.pow_succ]; omega
theorem mod3 (m : Nat) : (3:Int)^(2*m) % 8 = 1 ∧ (3:Int)^(2*m+1) % 8 = 3 := by
  induction m with
  | zero => decide
  | succ m ih => rw [show 2*(m+1) = 2*m+1+1 by omega, Int.pow_succ, Int.pow_succ]; omega
theorem neg1 (m : Nat) : (-1:Int)^(2*m) = 1 ∧ (-1:Int)^(2*m+1) = -1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [show 2*(m+1) = 2*m+1+1 by omega, Int.pow_succ, Int.pow_succ]; omega
/-- 3^(2^(j+1) q) - 1 = 2^(j+3) times an odd number, q odd -/
theorem lte (j m : Nat) : ∃ o : Int, 3^(2^(j+1)*(2*m+1)) - 1 = 2^(j+3)*o ∧ o % 2 = 1 := by
  induction j with
  | zero =>
    have h := mod9 m
    have e : (3:Int)^(2^(0+1)*(2*m+1)) = 9^(2*m+1) := by rw [Int.pow_mul]; rfl
    rw [e]
    exact ⟨(9^(2*m+1)-1)/8, by omega, by omega⟩
  | succ j ih =>
    obtain ⟨o, h1, h2⟩ := ih
    have e : (3:Int)^(2^(j+1+1)*(2*m+1)) = 3^(2^(j+1)*(2*m+1)) * 3^(2^(j+1)*(2*m+1)) := by
      rw [← Int.pow_add]; congr 1; rw [Nat.pow_succ]; grind
    have h8 := (mod3 (2^j*(2*m+1))).1
    rw [show 2*(2^j*(2*m+1)) = 2^(j+1)*(2*m+1) by rw [Nat.pow_succ]; grind] at h8
    rw [e]
    generalize (3:Int)^(2^(j+1)*(2*m+1)) = x at *
    obtain ⟨y, hy⟩ : ∃ y, x + 1 = 2*(2*y+1) := ⟨(x+1)/4, by omega⟩
    refine ⟨o*(2*y+1), ?_, ?_⟩
    · have : x*x - 1 = (x-1)*(x+1) := by grind
      rw [this, h1, hy, show j+1+3 = j+3+1 by omega, Int.pow_succ (2:Int) (j+3)]; grind
    · rw [Int.mul_emod, h2]; omega

/-- **(1), k odd**: v((-1)^k - 3^k) = 4 -/
theorem clock1_odd (m : Nat) : Val 4 ((-1:G)^(2*m+1) - 3^(2*m+1)) := by
  rw [R1, R3, R_sub, (neg1 m).2]
  have h := (mod3 m).2
  rw [show (-1:Int) - 3^(2*m+1) = 2^2*((-1 - 3^(2*m+1))/4) by omega]
  exact Val_R 2 _ (by omega)
/-- **(1), k even**: k = 2^j·q with q odd and j ≥ 1 (that is j = v₂(k)): v((-1)^k - 3^k) = 4 + 2j -/
theorem clock1_even (j k q : Nat) (hj : 1 ≤ j) (hq : q % 2 = 1) (hk : k = 2^j*q) :
    Val (4 + 2*j) ((-1:G)^k - 3^k) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, q = 2*m+1 := ⟨q/2, by omega⟩
  obtain ⟨o, h1, h2⟩ := lte i m
  have hn := (neg1 (2^i*(2*m+1))).1
  rw [show 2*(2^i*(2*m+1)) = 2^(i+1)*(2*m+1) by rw [Nat.pow_succ]; grind] at hn
  subst hk
  rw [R1, R3, R_sub, hn, show 4 + 2*(i+1) = 2*(i+3) by omega]
  generalize (3:Int)^(2^(i+1)*(2*m+1)) = x at *
  rw [show 1 - x = 2^(i+3)*(-o) by rw [Int.mul_neg, ← h1]; omega]
  exact Val_R _ _ (by omega)
/-- **(1), h**: v((-1)^k + 3^k) = 2 for every k ≥ 0 -/
theorem clock1_h (k : Nat) : Val 2 ((-1:G)^k + 3^k) := by
  rw [R1, R3, R_add]
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2*m ∨ k = 2*m+1 := ⟨k/2, by omega⟩
  · have h := (mod3 m).1; rw [(neg1 m).1]
    rw [show (1:Int) + 3^(2*m) = 2^1*((1 + 3^(2*m))/2) by omega]
    exact Val_R 1 _ (by omega)
  · have h := (mod3 m).2; rw [(neg1 m).2]
    rw [show (-1:Int) + 3^(2*m+1) = 2^1*((-1 + 3^(2*m+1))/2) by omega]
    exact Val_R 1 _ (by omega)

theorem pow3' (k : Nat) : ((-1:G)^k = 1 ∨ (-1:G)^k = -1) ∧ ∃ q : G, (3:G)^k = (-1)^k + p^3*q := by
  induction k with
  | zero => exact ⟨.inl rfl, 0, by grind⟩
  | succ k ih =>
    obtain ⟨h1, q, h2⟩ := ih
    have a : (-1:G)^(k+1) = -(-1)^k := by grind
    refine ⟨by rcases h1 with h|h <;> rw [a, h] <;> decide, 3*q - p*(-1)^k, ?_⟩
    have : (3:G)^(k+1) = 3^k*3 := by grind
    rw [this, h2, a]; have := p4; grind

/-- **(2), first part**: if π³ divides c, u(3^k x + c) = (-1)^k u(x) -/
theorem clock2_a (k : Nat) (x c : G) (hx : ¬ Even x) (hc : ValGe 3 c) :
    ¬ Even (3^k*x + c) ∧ u (3^k*x + c) = (-1)^k*u x := by
  obtain ⟨t, ht⟩ := odd_form x hx
  obtain ⟨s, hs⟩ := hc
  obtain ⟨h1, q, h2⟩ := pow3' k
  have hU := isU_mul h1 (u_isU x)
  have e : 3^k*x + c = (-1)^k*u x + p^3*(q*x + (-1)^k*t + s) := by
    rw [h2, hs]
    have : ((-1:G)^k + p^3*q)*x = (-1)^k*x + p^3*(q*x) := by grind
    rw [this]
    have : (-1:G)^k*x = (-1)^k*u x + p^3*((-1)^k*t) := by
      rw [show (-1:G)^k*u x + p^3*((-1)^k*t) = (-1)^k*(u x + p^3*t) by grind, ← ht]
    rw [this]; grind
  rw [e]; exact ⟨odd_not _ hU, u_spec _ hU⟩
/-- **(2), second part**: if v(c) = 2, u(3^k x + c) = -(-1)^k u(x) -/
theorem clock2_b (k : Nat) (x c : G) (hx : ¬ Even x) (hc : Val 2 c) :
    ¬ Even (3^k*x + c) ∧ u (3^k*x + c) = -((-1)^k*u x) := by
  obtain ⟨s, hs, ho⟩ := hc
  obtain ⟨h1, _⟩ := pow3' k
  have hU := isU_mul h1 (u_isU x)
  obtain ⟨a, b⟩ := clock2_a k x 0 hx ⟨0, by grind⟩
  obtain ⟨t, ht⟩ := odd_form _ a
  rw [b] at ht
  generalize (-1:G)^k*u x = e at *
  obtain ⟨w, hw⟩ := odd_form s ho
  have key : ∃ r, 2*e + p^2*u s = p^3*r := by
    have hs' := u_isU s
    generalize u s = f at *
    have hd : p^3 = ⟨-2,2⟩ := by decide
    rcases hU with h|h|h|h <;> rcases hs' with h'|h'|h'|h' <;> subst h <;> subst h' <;>
      first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨-1, by decide⟩
      | exact ⟨⟨0,1⟩, by decide⟩ | exact ⟨⟨0,-1⟩, by decide⟩
      | exact ⟨⟨1,1⟩, by decide⟩ | exact ⟨⟨-1,-1⟩, by decide⟩
      | exact ⟨⟨1,-1⟩, by decide⟩ | exact ⟨⟨-1,1⟩, by decide⟩
  obtain ⟨r, hr⟩ := key
  have e1 : 3^k*x + c = -e + p^3*(t + r + p^2*w) := by
    have : 3^k*x + c = (3^k*x + 0) + c := by grind
    rw [this, ht, hs]
    have : p^2*s = p^2*u s + p^3*(p^2*w) := by
      rw [show p^2*u s + p^3*(p^2*w) = p^2*(u s + p^3*w) by grind, ← hw]
    rw [this, show p^2*u s = p^3*r - 2*e by rw [← hr]; grind]
    exact (by intros; grind : ∀ e t r w : G, e + p^3*t + (p^3*r - 2*e + p^3*(p^2*w)) = -e + p^3*(t + r + p^2*w)) e t r w
  rw [e1]; exact ⟨odd_not _ (isU_neg hU), u_spec _ (isU_neg hU)⟩

/-- core of (3) and (4): s, g odd. Of the four units u₀, -u₀, i·u₀, -i·u₀ the first gives v(3s+gu) ≥ 3,
    the second gives 2, the other two give 1. -/
theorem four_units (s g : G) (hs : ¬ Even s) (hg : ¬ Even g) :
    ∃ u0, IsU u0 ∧ ValGe 3 (3*s + g*u0) ∧ Val 2 (3*s + g*(-u0)) ∧
      Val 1 (3*s + g*(⟨0,1⟩*u0)) ∧ Val 1 (3*s + g*(-(⟨0,1⟩*u0))) := by
  obtain ⟨a, ha⟩ := odd_form (3*s) (odd_mul odd_3 hs)
  obtain ⟨b, hb⟩ := odd_form g hg
  have he := u_isU (3*s); have hf := u_isU g
  generalize u (3*s) = e at *; generalize u g = f at *
  obtain ⟨u0, h0, h1⟩ : ∃ u0, IsU u0 ∧ f*u0 = -e := by
    rcases he with h|h|h|h <;> rcases hf with h'|h'|h'|h' <;> subst h <;> subst h' <;>
      first
      | exact ⟨1, by decide, by decide⟩ | exact ⟨-1, by decide, by decide⟩
      | exact ⟨⟨0,1⟩, by decide, by decide⟩ | exact ⟨⟨0,-1⟩, by decide, by decide⟩
  have gen : ∀ w : G, 3*s + g*(w*u0) = e*(1-w) + p^3*(a + b*(w*u0)) := by
    intro w
    have : g*(w*u0) = w*(f*u0) + p^3*(b*(w*u0)) := by rw [hb]; grind
    rw [this, h1, ha]; grind
  have hI : p^2*(⟨0,-1⟩:G) = 1 - (-1) := by decide
  have hJ : p*(⟨0,-1⟩:G) = 1 - ⟨0,1⟩ := by decide
  have hK : p*(1:G) = 1 - (-⟨0,1⟩) := by decide
  refine ⟨u0, h0, ⟨a + b*u0, ?_⟩, ⟨e*⟨0,-1⟩ + p*(a + b*(-1*u0)), ?_, ?_⟩,
    ⟨e*⟨0,-1⟩ + p*(p*(a + b*(⟨0,1⟩*u0))), ?_, ?_⟩, ⟨e*1 + p*(p*(a + b*(-⟨0,1⟩*u0))), ?_, ?_⟩⟩
  · have := gen 1
    rw [show g*u0 = g*(1*u0) by grind, this]; grind
  · rw [show g*(-u0) = g*(-1*u0) by grind, gen, ← hI]; generalize (⟨0,-1⟩:G) = w; grind
  · exact odd_add (odd_mul (odd_U he) (by decide)) _
  · rw [gen, ← hJ]; generalize (⟨0,-1⟩:G) = w; grind
  · exact odd_add (odd_mul (odd_U he) (by decide)) _
  · rw [show g*(-((⟨0,1⟩:G)*u0)) = g*(-⟨0,1⟩*u0) by generalize (⟨0,1⟩:G) = w; grind, gen, ← hK]; grind
  · exact odd_add (odd_mul (odd_U he) (by decide)) _

/-- c' = (3c + g u)/π³ exists and is unique when π³ divides the numerator: `ClockStep c g u c'` -/
def ClockStep (c g w c' : G) : Prop := p^3*c' = 3*c + g*w
theorem ClockStep.unique {c g w a b : G} (h : ClockStep c g w a) (h' : ClockStep c g w b) : a = b := by
  have h : p*(p*(p*a)) = p*(p*(p*b)) := by unfold ClockStep at *; grind
  exact p_cancel (p_cancel (p_cancel h))

/-- **(3), v(c) < a**: v(c') = v(c) - 3 -/
theorem clock3_lt (a n : Nat) (g c w : G) (hg : Val a g) (hc : Val n c) (hn : 3 ≤ n) (h : n < a) :
    ∃ c', ClockStep c g w c' ∧ Val (n-3) c' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, a = m+3+1+r := ⟨a-(m+4), by omega⟩
  obtain ⟨s, hs, ho⟩ := hc; obtain ⟨t, ht, _⟩ := hg
  refine ⟨p^m*(3*s + p*(p^r*t*w)), ?_, _, rfl, odd_add (odd_mul odd_3 ho) _⟩
  unfold ClockStep; rw [hs, ht]; grind
/-- **(3), v(c) > a or c = 0**: v(c') = a - 3 -/
theorem clock3_gt (a : Nat) (g c w : G) (hg : Val a g) (ha : 3 ≤ a) (hw : IsU w)
    (hc : ValGe (a+1) c) : ∃ c', ClockStep c g w c' ∧ Val (a-3) c' := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m+3 := ⟨a-3, by omega⟩
  obtain ⟨s, hs⟩ := hc; obtain ⟨t, ht, ho⟩ := hg
  refine ⟨p^m*(t*w + p*(3*s)), ?_, _, rfl, odd_add (odd_mul ho (odd_U hw)) _⟩
  unfold ClockStep; rw [hs, ht]; grind
theorem gate {m n : Nat} {c g w s t : G} (hs : c = p^m*s) (ht : g = p^m*t) (N : Nat) (hN : m + n = N + 3) :
    (Val n (3*s + t*w) → ∃ c', ClockStep c g w c' ∧ Val N c') ∧
    (ValGe n (3*s + t*w) → ∃ c', ClockStep c g w c' ∧ ValGe N c') := by
  have key : ∀ r, 3*s + t*w = p^n*r → ClockStep c g w (p^N*r) := by
    intro r hr
    unfold ClockStep
    have h1 : 3*c + g*w = p^m*(3*s + t*w) := by rw [hs, ht]; grind
    have h2 : p^m*p^n = p^3*p^N := by
      have : p^(m+n) = p^(N+3) := by rw [hN]
      grind
    rw [h1, hr, show p^m*(p^n*r) = (p^m*p^n)*r by grind, h2]; grind
  exact ⟨fun ⟨r, h, o⟩ => ⟨_, key r h, r, rfl, o⟩, fun ⟨r, h⟩ => ⟨_, key r h, r, rfl⟩⟩
/-- **(3), v(c) = a**: two units give v(c') = a-2, one gives a-1, one gives at least a -/
theorem clock3_eq (a : Nat) (g c : G) (hg : Val a g) (ha : 3 ≤ a) (hc : Val a c) :
    ∃ u0, IsU u0 ∧
      (∃ c', ClockStep c g u0 c' ∧ ValGe a c') ∧ (∃ c', ClockStep c g (-u0) c' ∧ Val (a-1) c') ∧
      (∃ c', ClockStep c g (⟨0,1⟩*u0) c' ∧ Val (a-2) c') ∧
      (∃ c', ClockStep c g (-(⟨0,1⟩*u0)) c' ∧ Val (a-2) c') := by
  obtain ⟨s, hs, ho⟩ := hc; obtain ⟨t, ht, ho'⟩ := hg
  obtain ⟨u0, h0, h1, h2, h3, h4⟩ := four_units s t ho ho'
  exact ⟨u0, h0, (gate hs ht a (by omega)).2 h1, (gate hs ht (a-1) (by omega)).1 h2,
    (gate hs ht (a-2) (by omega)).1 h3, (gate hs ht (a-2) (by omega)).1 h4⟩
/-- **(4)** v(c) = 2, h = (-1)^k + 3^k, k ≥ 0, c' = (3c - h u)/π³: two units give v(c') = 0, one 1,
    one at least 2 -/
theorem clock4 (k : Nat) (c : G) (hc : Val 2 c) :
    ∃ u0, IsU u0 ∧
      (∃ c', p^3*c' = 3*c - ((-1)^k + 3^k)*u0 ∧ ValGe 2 c') ∧
      (∃ c', p^3*c' = 3*c - ((-1)^k + 3^k)*(-u0) ∧ Val 1 c') ∧
      (∃ c', p^3*c' = 3*c - ((-1)^k + 3^k)*(⟨0,1⟩*u0) ∧ Val 0 c') ∧
      (∃ c', p^3*c' = 3*c - ((-1)^k + 3^k)*(-(⟨0,1⟩*u0)) ∧ Val 0 c') := by
  obtain ⟨t, ht, ho'⟩ := clock1_h k
  generalize (-1:G)^k + 3^k = h at *
  obtain ⟨s, hs, ho⟩ := hc
  have hn : -h = p^2*(-t) := by rw [ht]; grind
  have ho2 : ¬ Even (-t) := by unfold Even at *; simp; omega
  obtain ⟨u0, h0, h1, h2, h3, h4⟩ := four_units s (-t) ho ho2
  have conv : ∀ w c', ClockStep c (-h) w c' → p^3*c' = 3*c - h*w := by
    intro w c' H; unfold ClockStep at H; rw [H]; grind
  refine ⟨u0, h0, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c', a, b⟩ := (gate hs hn 2 (by omega)).2 h1; exact ⟨c', conv _ _ a, b⟩
  · obtain ⟨c', a, b⟩ := (gate hs hn 1 (by omega)).1 h2; exact ⟨c', conv _ _ a, b⟩
  · obtain ⟨c', a, b⟩ := (gate hs hn 0 (by omega)).1 h3; exact ⟨c', conv _ _ a, b⟩
  · obtain ⟨c', a, b⟩ := (gate hs hn 0 (by omega)).1 h4; exact ⟨c', conv _ _ a, b⟩
/-- the four units listed are all four of them, distinct -/
theorem unit_four (e u0 : G) (h : IsU u0) (he : IsU e) :
    e = u0 ∨ e = -u0 ∨ e = ⟨0,1⟩*u0 ∨ e = -(⟨0,1⟩*u0) := by
  rcases h with h|h|h|h <;> rcases he with h'|h'|h'|h' <;> subst h <;> subst h' <;> decide
/-- three forced steps from an odd point: 3x + u(x) is divisible by π³ -/
theorem three_steps (x : G) (hx : ¬ Even x) : ∃ x', p^3*x' = 3*x + u x := by
  obtain ⟨t, ht⟩ := odd_form x hx
  refine ⟨3*t - p*u x, ?_⟩
  have h : 3*x = 3*(u x + p^3*t) := by rw [← ht]
  rw [h]; generalize u x = e; have := p4; grind
theorem bridge_alg {q x y c e f x' y' g : G} (hy : y = q*x + c) (h1 : p^3*x' = 3*x + e)
    (h2 : p^3*y' = 3*y + f) (hg : f - q*e = g*e) : p^3*(y' - q*x') = 3*c + g*e := by
  have : p^3*(y' - q*x') = p^3*y' - q*(p^3*x') := by grind
  rw [this, h1, h2, hy, ← hg]; grind
/-- **bridge for (3)**: x and y = 3^k x + c odd, π³ ∣ c. After 3 divisions each, the new gap
    y' - 3^k x' is exactly the c' of `ClockStep` with g = (-1)^k - 3^k and unit u(x) -/
theorem bridge3 (k : Nat) (x c : G) (hx : ¬ Even x) (hc : ValGe 3 c) :
    ∃ x' y', p^3*x' = 3*x + u x ∧ p^3*y' = 3*(3^k*x + c) + u (3^k*x + c) ∧
      ClockStep c ((-1)^k - 3^k) (u x) (y' - 3^k*x') := by
  obtain ⟨ho, hu⟩ := clock2_a k x c hx hc
  obtain ⟨x', h1⟩ := three_steps x hx; obtain ⟨y', h2⟩ := three_steps _ ho
  exact ⟨x', y', h1, h2, bridge_alg rfl h1 h2 (by rw [hu]; grind)⟩
/-- **bridge for (4)**: the same with v(c) = 2 and h = (-1)^k + 3^k -/
theorem bridge4 (k : Nat) (x c : G) (hx : ¬ Even x) (hc : Val 2 c) :
    ∃ x' y', p^3*x' = 3*x + u x ∧ p^3*y' = 3*(3^k*x + c) + u (3^k*x + c) ∧
      p^3*(y' - 3^k*x') = 3*c - ((-1)^k + 3^k)*u x := by
  obtain ⟨ho, hu⟩ := clock2_b k x c hx hc
  obtain ⟨x', h1⟩ := three_steps x hx; obtain ⟨y', h2⟩ := three_steps _ ho
  refine ⟨x', y', h1, h2, ?_⟩
  rw [bridge_alg rfl h1 h2 (g := -((-1)^k + 3^k)) (by rw [hu]; grind)]; grind
end G


/-! ### Abstract part: a binary tree of states -/
namespace Tree
open Classical
variable {S : Type} (f g : S → S) (Fu Go : S → Prop)
/-- proportion of the 2^n descendants not merged yet -/
noncomputable def q : Nat → S → Rat
  | 0, s => if Fu s then 0 else 1
  | n+1, s => (q n (f s) + q n (g s))/2
/-- proportion of the paths of length n that have met neither merging nor good states -/
noncomputable def r : Nat → S → Rat
  | 0, s => if Fu s ∨ Go s then 0 else 1
  | n+1, s => if Fu s ∨ Go s then 0 else (r n (f s) + r n (g s))/2
/-- merging can be reached in n steps -/
def Arr : Nat → S → Prop
  | 0, s => Fu s
  | n+1, s => Arr n (f s) ∨ Arr n (g s)
def h : Nat → Rat
  | 0 => 1
  | n+1 => h n / 2
theorem h_pos (n : Nat) : 0 < h n ∧ h n ≤ 1 := by
  induction n with
  | zero => simp [h]; decide
  | succ n ih => simp only [h]; grind
variable {f g Fu Go}
variable (ass : ∀ s, Fu s → Fu (f s) ∧ Fu (g s))
include ass
theorem q_fu (n : Nat) (s : S) (hs : Fu s) : q f g Fu n s = 0 := by
  induction n generalizing s with
  | zero => simp [q, hs]
  | succ n ih => simp only [q]; rw [ih _ (ass s hs).1, ih _ (ass s hs).2]; grind
omit ass in
theorem q_le (n : Nat) (s : S) : 0 ≤ q f g Fu n s ∧ q f g Fu n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [q]; split <;> grind
  | succ n ih => simp only [q]; have := ih (f s); have := ih (g s); grind
omit ass in
theorem r_le (n : Nat) (s : S) : 0 ≤ r f g Fu Go n s ∧ r f g Fu Go n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [r]; split <;> grind
  | succ n ih => simp only [r]; have := ih (f s); have := ih (g s); split <;> grind
theorem Arr_succ (n : Nat) (s : S) (hs : Arr f g Fu n s) : Arr f g Fu (n+1) s := by
  induction n generalizing s with
  | zero => exact .inl (ass s hs).1
  | succ n ih => exact hs.elim (fun h => .inl (ih _ h)) (fun h => .inr (ih _ h))
theorem Arr_mono {n m : Nat} (hm : n ≤ m) (s : S) (hs : Arr f g Fu n s) : Arr f g Fu m s := by
  induction hm with
  | refl => exact hs
  | step _ ih => exact Arr_succ ass _ s ih

noncomputable def bo (n : Nat) (s : S) (f g : S → S) (Fu : S → Prop) : Rat := if Arr f g Fu n s then h n else 0
omit ass in
theorem bo_le (n : Nat) (s : S) : 0 ≤ bo n s f g Fu ∧ bo n s f g Fu ≤ 1 := by
  unfold bo; have := h_pos n; split <;> grind
omit ass in
theorem bo_succ (n : Nat) (s : S) : bo (n+1) s f g Fu ≤ (bo n (f s) f g Fu + bo n (g s) f g Fu)/2 := by
  have := h_pos n
  unfold bo; simp only [Arr, h]
  by_cases a : Arr f g Fu n (f s) <;> by_cases b : Arr f g Fu n (g s) <;> simp only [a, b, or_true, true_or, or_self, if_true, if_false] <;> grind

omit ass in
/-- a block of m steps: the mean of W does not increase and a part of the paths merges -/
theorem block (W : S → Rat) (hW : ∀ s, 0 ≤ W s) (sup : ∀ s, ¬ Fu s → ¬ Go s → W (f s) + W (g s) ≤ 2*W s)
    (n : Nat) (l : Rat) (hl : 0 ≤ l) (H : ∀ s, r f g Fu Go n s ≤ W s + l) (m : Nat) (s : S) :
    r f g Fu Go (m+n) s ≤ W s + l*(1 - bo m s f g Fu) := by
  induction m generalizing s with
  | zero =>
    rw [Nat.zero_add]
    by_cases hs : Fu s
    · have : r f g Fu Go n s = 0 := by cases n <;> simp [r, hs]
      have h2 : bo 0 s f g Fu = 1 := by simp [bo, Arr, hs, h]
      have := hW s; rw [h2]; grind
    · have h2 : bo 0 s f g Fu = 0 := by simp [bo, Arr, hs]
      have := H s; rw [h2]; grind
  | succ m ih =>
    rw [show m+1+n = (m+n)+1 by omega]; simp only [r]
    have b1 := bo_le (f := f) (g := g) (Fu := Fu) (m+1) s
    have h0 : 0 ≤ l*(1 - bo (m+1) s f g Fu) := Rat.mul_nonneg hl (by grind)
    split
    · have := hW s; grind
    · rename_i hs
      have h1 := ih (f s); have h2 := ih (g s)
      have h3 := sup s (fun h => hs (.inl h)) (fun h => hs (.inr h))
      have h4 := Rat.mul_le_mul_of_nonneg_left (bo_succ (f := f) (g := g) (Fu := Fu) m s) hl
      generalize bo m (f s) f g Fu = x at *
      generalize bo m (g s) f g Fu = y at *
      generalize bo (m+1) s f g Fu = z at *
      grind

def pw (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => x * pw x n
omit ass in
theorem pw_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ pw x n := by
  induction n with
  | zero => simp [pw]; decide
  | succ n ih => exact Rat.mul_nonneg hx ih
omit ass in
theorem pw_bern {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : Nat) : pw (1-x) n * (1 + (n:Rat)*x) ≤ 1 := by
  induction n with
  | zero => simp only [pw]; grind
  | succ n ih =>
    have hp := pw_nonneg (x := 1-x) (by grind) n
    have hn : (0:Rat) ≤ (n:Rat) := by exact_mod_cast Nat.zero_le n
    have e : ((n+1:Nat):Rat) = (n:Rat)+1 := by grind
    simp only [pw]; rw [e]
    have h3 : 0 ≤ pw (1-x) n * (((n:Rat)+1)*(x*x)) := Rat.mul_nonneg hp (Rat.mul_nonneg (by grind) (Rat.mul_nonneg h0 h0))
    grind
omit ass in
theorem arch (x : Rat) : ∃ n : Nat, x ≤ (n:Rat) := by
  refine ⟨x.ceil.toNat, ?_⟩
  have h1 : x ≤ (x.ceil : Rat) := Rat.le_ceil
  have h2 : ((x.ceil:Int):Rat) ≤ ((x.ceil.toNat:Int):Rat) := by
    exact_mod_cast Int.self_le_toNat _
  exact Rat.le_trans h1 (by exact_mod_cast h2)
omit ass in
theorem pw_small {x e : Rat} (h0 : 0 < x) (h1 : x ≤ 1) (he : 0 < e) : ∃ n, pw (1-x) n ≤ e := by
  obtain ⟨n, hn⟩ := arch (1/(x*e))
  refine ⟨n, ?_⟩
  have hb := pw_bern (Rat.le_of_lt h0) h1 n
  have hp := pw_nonneg (x := 1-x) (by grind) n
  have hxe : 0 < x*e := Rat.mul_pos h0 he
  have h3 : 1 ≤ (n:Rat)*(x*e) := by
    have := Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt hxe)
    have h4 : 1/(x*e)*(x*e) = 1 := by rw [Rat.div_mul_cancel (by grind)]
    grind
  -- pw * n x ≤ 1 ≤ n x e
  false_or_by_contra
  rename_i hc
  have hc : e < pw (1-x) n := by grind
  have hnx : 0 ≤ (n:Rat)*x := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le n) (Rat.le_of_lt h0)
  have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hc) hnx
  have hp2 : 0 < pw (1-x) n := by grind
  grind

omit ass in
/-- from every state, sooner or later one meets merging or a good state, except for a small proportion -/
theorem return_bound (W : S → Rat) (hW : ∀ s, 0 ≤ W s) (sup : ∀ s, ¬ Fu s → ¬ Go s → W (f s) + W (g s) ≤ 2*W s)
    (rag : ∀ L : Rat, ∃ K, ∀ s, W s ≤ L → Arr f g Fu K s) (s : S) (e : Rat) (he : 0 < e) :
    ∃ n, r f g Fu Go n s ≤ e := by
  -- L large: W s / L ≤ e/2
  have hL : ∃ L : Rat, 0 < L ∧ W s * (1/L) ≤ e/2 := by
    refine ⟨2*(W s + 1)/e, ?_, ?_⟩
    · have := hW s; rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 he)
    · have h1 := hW s
      have h2 : 1/(2*(W s + 1)/e) = e/(2*(W s+1)) := by grind
      rw [h2]
      have h3 : W s * (e/(2*(W s+1))) = (e/2)*(W s * (1/(W s+1))) := by grind
      rw [h3]
      have h4 : W s * (1/(W s+1)) ≤ 1 := by
        have : (W s+1)*(1/(W s+1)) = 1 := by grind
        have h5 : 0 < 1/(W s+1) := by rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 (by grind))
        grind
      have := Rat.mul_le_mul_of_nonneg_left h4 (show 0 ≤ e/2 by grind)
      grind
  obtain ⟨L, hL, hs⟩ := hL
  obtain ⟨K, hK⟩ := rag L
  have hi : 0 < 1/L := by rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 hL)
  have hLi : L*(1/L) = 1 := by grind
  generalize 1/L = i at *
  have hh := h_pos K
  have main : ∀ j, ∀ s, r f g Fu Go (j*K) s ≤ W s * i + pw (1 - h K) j := by
    intro j
    induction j with
    | zero =>
      intro s; have := (r_le (f := f) (g := g) (Fu := Fu) (Go := Go) (0*K) s).2
      have := Rat.mul_nonneg (hW s) (Rat.le_of_lt hi)
      simp only [pw]; grind
    | succ j ih =>
      intro s
      have hp := pw_nonneg (x := 1 - h K) (by grind) j
      have hp' := pw_nonneg (x := 1 - h K) (by grind) (j+1)
      by_cases c : W s ≤ L
      · have := block (f := f) (g := g) (Fu := Fu) (Go := Go) (fun s => W s * i)
          (fun s => Rat.mul_nonneg (hW s) (Rat.le_of_lt hi))
          (fun s h1 h2 => by have := Rat.mul_le_mul_of_nonneg_right (sup s h1 h2) (Rat.le_of_lt hi); grind)
          (j*K) _ hp ih K s
        rw [show (j+1)*K = K + j*K by rw [Nat.succ_mul]; omega]
        have hb : bo K s f g Fu = h K := by simp [bo, hK s c]
        rw [hb] at this; simp only [pw]; grind
      · have h1 := (r_le (f := f) (g := g) (Fu := Fu) (Go := Go) ((j+1)*K) s).2
        have := Rat.mul_le_mul_of_nonneg_right (show L ≤ W s by grind) (Rat.le_of_lt hi)
        grind
  obtain ⟨j, hj⟩ := pw_small hh.1 hh.2 (show 0 < e/2 by grind)
  exact ⟨j*K, by have := main j s; grind⟩

/-- from a state that can merge in m steps -/
theorem one_step (d : Rat) (hd0 : 0 ≤ d) (H : ∀ s, ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ d) (m : Nat) (s : S) :
    ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ d*(1 - bo m s f g Fu) := by
  induction m generalizing s with
  | zero =>
    by_cases hs : Fu s
    · refine ⟨0, fun n _ => ?_⟩; rw [q_fu ass n s hs]
      exact Rat.mul_nonneg hd0 (by have := bo_le (f := f) (g := g) (Fu := Fu) 0 s; grind)
    · obtain ⟨N, hN⟩ := H s
      have h2 : bo 0 s f g Fu = 0 := by simp [bo, Arr, hs]
      exact ⟨N, fun n hn => by rw [h2]; have := hN n hn; grind⟩
  | succ m ih =>
    obtain ⟨N1, h1⟩ := ih (f s); obtain ⟨N2, h2⟩ := ih (g s)
    refine ⟨N1+N2+1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    have h1 := h1 n (by omega); have h2 := h2 n (by omega)
    have h4 := Rat.mul_le_mul_of_nonneg_left (bo_succ (f := f) (g := g) (Fu := Fu) m s) hd0
    simp only [q]; grind

theorem two_step (d : Rat) (hd0 : 0 ≤ d) (H : ∀ s, ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ d) (K : Nat)
    (hG : ∀ s, Go s → Arr f g Fu K s) (m : Nat) (s : S) :
    ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ d*(1 - h K) + r f g Fu Go m s := by
  have hh := h_pos K
  have h0 : 0 ≤ d*(1 - h K) := Rat.mul_nonneg hd0 (by grind)
  have hF : ∀ m s, Fu s ∨ Go s → ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ d*(1 - h K) + r f g Fu Go m s := by
    intro m s hs
    have hr := (r_le (f := f) (g := g) (Fu := Fu) (Go := Go) m s).1
    rcases hs with hs | hs
    · exact ⟨0, fun n _ => by rw [q_fu ass n s hs]; grind⟩
    · obtain ⟨N, hN⟩ := one_step ass d hd0 H K s
      have hb : bo K s f g Fu = h K := by simp [bo, hG s hs]
      rw [hb] at hN
      exact ⟨N, fun n hn => by have := hN n hn; grind⟩
  induction m generalizing s with
  | zero =>
    by_cases hs : Fu s ∨ Go s
    · exact hF 0 s hs
    · refine ⟨0, fun n _ => ?_⟩
      have := (q_le (f := f) (g := g) (Fu := Fu) n s).2
      simp only [r, hs, if_false]; grind
  | succ m ih =>
    by_cases hs : Fu s ∨ Go s
    · exact hF _ s hs
    · obtain ⟨N1, h1⟩ := ih (f s); obtain ⟨N2, h2⟩ := ih (g s)
      refine ⟨N1+N2+1, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
      have h1 := h1 n (by omega); have h2 := h2 n (by omega)
      simp only [q, r, hs, if_false]; grind

/-- **Abstract lemma.** W ≥ 0 does not increase on average outside the good states; where W is bounded,
    merging can be reached in a bounded number of steps; in the good states W is bounded.
    Then from every state the unmerged proportion tends to 0. -/
theorem merging_certain (W : S → Rat) (hW : ∀ s, 0 ≤ W s)
    (sup : ∀ s, ¬ Fu s → ¬ Go s → W (f s) + W (g s) ≤ 2*W s)
    (rag : ∀ L : Rat, ∃ K, ∀ s, W s ≤ L → Arr f g Fu K s) (L0 : Rat) (hG : ∀ s, Go s → W s ≤ L0)
    (s : S) (e : Rat) (he : 0 < e) : ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ e := by
  obtain ⟨K, hK⟩ := rag L0
  have hh := h_pos K
  have main : ∀ j, ∀ s, ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ pw (1 - h K) j + e/2 := by
    intro j
    induction j with
    | zero => intro s; exact ⟨0, fun n _ => by have := (q_le (f := f) (g := g) (Fu := Fu) n s).2; simp only [pw]; grind⟩
    | succ j ih =>
      intro s
      have hp := pw_nonneg (x := 1 - h K) (by grind) j
      obtain ⟨m, hm⟩ := return_bound W hW sup rag s (h K * (e/2)) (Rat.mul_pos hh.1 (by grind))
      obtain ⟨N, hN⟩ := two_step ass (pw (1 - h K) j + e/2) (by grind) ih K (fun s hs => hK s (hG s hs)) m s
      exact ⟨N, fun n hn => by have := hN n hn; simp only [pw]; grind⟩
  obtain ⟨j, hj⟩ := pw_small hh.1 hh.2 (show 0 < e/2 by grind)
  obtain ⟨N, hN⟩ := main j s
  exact ⟨N, fun n hn => by have := hN n hn; grind⟩
end Tree

namespace G
/-! ### Orbits digit by digit -/
/-- constant: 1/√2 < κ = 0.7072 -/
def κ : Rat := 7072/10000
/-- state of an orbit: value v at the last free time, pending divisions r, multiplications m, series P -/
structure Orb where
  v : G
  r : Nat
  m : Nat
  P : Rat
def half3 (v : G) : G := halve (halve (halve (3*v + u v)))
def stp (o : Orb) : Orb :=
  if o.r = 0 then if Even o.v then ⟨halve o.v, 0, o.m, κ*o.P⟩ else ⟨o.v, 2, o.m+1, κ*(3*o.P+1)⟩
  else if o.r = 1 then ⟨half3 o.v, 0, o.m, κ*o.P⟩ else ⟨o.v, 1, o.m, κ*o.P⟩
def orb (a : G) (P0 : Rat) (z : G) : Nat → Orb
  | 0 => ⟨z + a, 0, 0, P0⟩
  | t+1 => stp (orb a P0 z t)

theorem half3_eq {e : G} (t : G) (h : IsU e) : half3 (e + p^3*t) = 3*t - p*e := by
  unfold half3; rw [u_spec t h, show 3*(e+p^3*t)+e = p*(p*(p*(3*t - p*e))) by have := p4; grind, dim_p, dim_p, dim_p]
theorem half3_spec {v : G} (h : ¬ Even v) : p^3*half3 v = 3*v + u v := by
  obtain ⟨t, ht⟩ := odd_form v h
  have hu := u_isU v
  generalize u v = e at *; subst ht
  rw [half3_eq t hu]; have := p4; grind
theorem u_shift {v : G} (h : ¬ Even v) (s : G) : u (v + p^3*s) = u v ∧ ¬ Even (v + p^3*s) := by
  obtain ⟨t, ht⟩ := odd_form v h
  have hu := u_isU v
  have e : v + p^3*s = u v + p^3*(t+s) := by rw [show u v + p^3*(t+s) = (u v + p^3*t) + p^3*s by grind, ← ht]
  rw [e]; exact ⟨u_spec _ hu, odd_not _ hu⟩
theorem half3_shift {v : G} (h : ¬ Even v) (s : G) : half3 (v + p^3*s) = half3 v + 3*s := by
  have h1 := half3_spec h; have h2 := half3_spec (u_shift h s).2
  rw [(u_shift h s).1] at h2
  have : p*(p*(p*half3 (v + p^3*s))) = p*(p*(p*(half3 v + 3*s))) := by grind
  exact p_cancel (p_cancel (p_cancel this))
theorem dim_shift {v : G} (h : Even v) (s : G) : halve (v + p*s) = halve v + s ∧ Even (v + p*s) := by
  obtain ⟨t, rfl⟩ := (even_iff v).1 h
  rw [show p*t + p*s = p*(t+s) by grind, dim_p, dim_p]; exact ⟨rfl, even_yes _⟩
theorem odd_shift {v : G} (h : ¬ Even v) (s : G) : ¬ Even (v + p*s) := by
  unfold Even at *; simp; omega

/-- after t digits, changing the later digits does not change r, m, P and shifts v in a known way (Theorem 4) -/
def Shift (o o' : Orb) (s : G) : Prop := o'.r = o.r ∧ o'.m = o.m ∧ o'.P = o.P ∧
  ((o.r = 0 ∧ o'.v = o.v + 3^o.m*s) ∨
   (o.r = 1 ∧ ¬ Even o.v ∧ ∃ m, o.m = m+1 ∧ o'.v = o.v + p^2*(3^m*s)) ∨
   (o.r = 2 ∧ ¬ Even o.v ∧ ∃ m, o.m = m+1 ∧ o'.v = o.v + p*(3^m*s)))
theorem Shift.stp {o o' : Orb} {s : G} (h : Shift o o' (p*s)) : Shift (stp o) (stp o') s := by
  obtain ⟨v, r, m, P⟩ := o; obtain ⟨v', r', m', P'⟩ := o'
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4; subst h1 h2 h3
  rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, ho, n, rfl, rfl⟩ | ⟨rfl, ho, n, rfl, rfl⟩
  · rw [show (3:G)^m'*(p*s) = p*(3^m'*s) by grind]
    by_cases hv : Even v
    · have := dim_shift hv (3^m'*s)
      simp only [G.stp, hv, this.2, if_true, this.1]
      exact ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · have := odd_shift hv (3^m'*s)
      simp only [G.stp, hv, this, if_true, if_false]
      exact ⟨rfl, rfl, rfl, .inr (.inr ⟨rfl, hv, m', rfl, rfl⟩)⟩
  · have := half3_shift ho (3^n*s)
    rw [show p^2*((3:G)^n*(p*s)) = p^3*(3^n*s) by grind]
    simp only [G.stp, this]
    exact ⟨rfl, rfl, rfl, .inl ⟨rfl, by simp; grind⟩⟩
  · refine ⟨rfl, rfl, rfl, .inr (.inl ⟨rfl, ho, n, rfl, ?_⟩)⟩
    simp [G.stp]; grind
theorem orb_shift (a : G) (P0 : Rat) (z : G) (t : Nat) (s : G) :
    Shift (orb a P0 z t) (orb a P0 (z + p^t*s) t) s := by
  induction t generalizing s with
  | zero => exact ⟨rfl, rfl, rfl, .inl ⟨rfl, by simp [orb]; grind⟩⟩
  | succ t ih => 
    have := (ih (p*s)).stp
    rw [show z + p^t*(p*s) = z + p^(t+1)*s by grind] at this
    exact this

/-- form of a state: r ≤ 2, and v odd if there are pending divisions -/
theorem orb_r (a : G) (P0 : Rat) (z : G) (t : Nat) :
    (orb a P0 z t).r = 0 ∨ ((orb a P0 z t).r = 1 ∧ ¬ Even (orb a P0 z t).v) ∨
     ((orb a P0 z t).r = 2 ∧ ¬ Even (orb a P0 z t).v) := by
  rcases (orb_shift a P0 z t 0).2.2.2 with h | h | h
  · exact .inl h.1
  · exact .inr (.inl ⟨h.1, h.2.1⟩)
  · exact .inr (.inr ⟨h.1, h.2.1⟩)

/-! link with the true iterates of V, and size (Theorem 9) -/
theorem V3 {v : G} (h : ¬ Even v) : Vn 3 v = half3 v ∧ od 3 v = 1 := by
  obtain ⟨t, ht⟩ := odd_form v h
  have hu := u_isU v
  generalize u v = e at *; subst ht
  rw [half3_eq t hu]
  have h1 := V_odd t hu
  have h2 : p^2*(3*t-p*e) = p*(p*(3*t-p*e)) := by grind
  constructor
  · simp only [Vn]; rw [h1, h2, V_even, V_even]
  · simp only [od, h, if_false]; rw [h1, h2, V_even, if_pos (even_yes _), if_pos (even_yes _)]
/-- at every time: number of steps t', true value and multiplications -/
theorem orb_V (a : G) (P0 : Rat) (z : G) (t : Nat) : ∃ t' m',
    Vn t' (z+a) = (orb a P0 z t).v ∧ od t' (z+a) = m' ∧
    (((orb a P0 z t).r = 0 ∧ t' = t ∧ m' = (orb a P0 z t).m) ∨
     ((orb a P0 z t).r = 1 ∧ t = t'+2 ∧ (orb a P0 z t).m = m'+1 ∧ ¬ Even (orb a P0 z t).v) ∨
     ((orb a P0 z t).r = 2 ∧ t = t'+1 ∧ (orb a P0 z t).m = m'+1 ∧ ¬ Even (orb a P0 z t).v)) := by
  induction t with
  | zero => exact ⟨0, 0, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | succ t ih =>
    obtain ⟨t', m', h1, h2, h3⟩ := ih
    simp only [orb]
    generalize orb a P0 z t = o at *
    obtain ⟨v, r, m, P⟩ := o
    simp only at h1 h2 h3
    rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, ho⟩ | ⟨rfl, rfl, rfl, ho⟩
    · by_cases hv : Even v
      · refine ⟨t'+1, _, ?_, rfl, .inl ?_⟩
        · rw [Vn_add, h1]; simp [Vn, V, stp, hv]
        · rw [od_add, h1, h2]; simp [od, stp, hv]
      · exact ⟨t', _, by simp [stp, hv, h1], rfl, .inr (.inr (by simp [stp, hv, h2]))⟩
    · refine ⟨t'+3, _, ?_, rfl, .inl ?_⟩
      · rw [Vn_add, h1, (V3 ho).1]; simp [stp]
      · rw [od_add, h1, h2, (V3 ho).2]; simp [stp]
    · exact ⟨t', _, by simp [stp, h1], rfl, .inr (.inl (by simp [stp, h2, ho]))⟩

/-- |z| ≤ r, with r rational -/
def Le (z : G) (r : Rat) : Prop := 0 ≤ r ∧ ((nsq z : Int) : Rat) ≤ r*r
theorem sq_nn (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind
theorem sq_le {x y : Rat} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  false_or_by_contra
  have h1 : 0 < x - y := by grind
  have h2 : 0 < x + y := by grind
  have := Rat.mul_pos h1 h2; grind
theorem Le.add {a b : G} {r s : Rat} (h1 : Le a r) (h2 : Le b s) : Le (a+b) (r+s) := by
  obtain ⟨hr, h1⟩ := h1; obtain ⟨hs, h2⟩ := h2
  refine ⟨by grind, ?_⟩
  have e1 : ((nsq a:Int):Rat) = (a.re:Rat)*a.re + (a.im:Rat)*a.im := by simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  have e2 : ((nsq b:Int):Rat) = (b.re:Rat)*b.re + (b.im:Rat)*b.im := by simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  have e3 : ((nsq (a+b):Int):Rat) = ((a.re:Rat)+b.re)*((a.re:Rat)+b.re) + ((a.im:Rat)+b.im)*((a.im:Rat)+b.im) := by
    simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  rw [e3]; rw [e1] at h1; rw [e2] at h2
  generalize (a.re:Rat) = x at *; generalize (a.im:Rat) = y at *
  generalize (b.re:Rat) = z at *; generalize (b.im:Rat) = w at *
  have key : x*z + y*w ≤ r*s := by
    apply sq_le (Rat.mul_nonneg hr hs)
    have h3 := sq_nn (x*w - y*z)
    have h4 := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ z*z+w*w by have := sq_nn z; have := sq_nn w; grind)
    have h5 := Rat.mul_le_mul_of_nonneg_left h2 (sq_nn r)
    grind
  grind
theorem nsqR_mul (a b : G) : ((nsq (a*b):Int):Rat) = (nsq a:Int)*(nsq b:Int) := by rw [nsq_mul, Rat.intCast_mul]
theorem Le.mono {a : G} {r s : Rat} (h : Le a r) (hs : r ≤ s) : Le a s :=
  ⟨by have := h.1; grind, by
    have h1 := Rat.mul_le_mul_of_nonneg_left hs h.1
    have h2 := Rat.mul_le_mul_of_nonneg_right hs (show 0 ≤ s by have := h.1; grind)
    have := h.2; grind⟩
end G

namespace G
/-! ### The waiting time (clock) as a decreasing function -/
/-- min(v(c), a) -/
def vt : Nat → G → Nat
  | 0, _ => 0
  | n+1, c => if Even c then 1 + vt n (halve c) else 0
theorem vt_ge (a : Nat) (c : G) (h : ValGe a c) : vt a c = a := by
  induction a generalizing c with
  | zero => rfl
  | succ a ih =>
    obtain ⟨s, rfl⟩ := h
    rw [show p^(a+1)*s = p*(p^a*s) by grind]
    simp only [vt, even_yes, if_true, dim_p]; rw [ih _ ⟨s, rfl⟩]; omega
theorem vt_lt (a n : Nat) (c : G) (hn : n < a) (h : Val n c) : vt a c = n := by
  induction a generalizing c n with
  | zero => omega
  | succ a ih =>
    obtain ⟨s, rfl, hs⟩ := h
    cases n with
    | zero => rw [show p^0*s = s by grind]; simp [vt, hs]
    | succ n =>
      rw [show p^(n+1)*s = p*(p^n*s) by grind]
      simp only [vt, even_yes, if_true, dim_p]; rw [ih n _ (by omega) ⟨s, rfl, hs⟩]; omega
theorem vt_le (a : Nat) (c : G) : vt a c ≤ a := by
  induction a generalizing c with
  | zero => simp [vt]
  | succ a ih => simp only [vt]; have := ih (halve c); split <;> omega
theorem val_cases (a : Nat) (c : G) : ValGe a c ∨ ∃ n, n < a ∧ Val n c := by
  induction a generalizing c with
  | zero => exact .inl ⟨c, by grind⟩
  | succ a ih =>
    by_cases h : Even c
    · obtain ⟨t, rfl⟩ := (even_iff c).1 h
      rcases ih t with ⟨s, rfl⟩ | ⟨n, hn, s, rfl, hs⟩
      · exact .inl ⟨s, by grind⟩
      · exact .inr ⟨n+1, by omega, s, by grind, hs⟩
    · exact .inr ⟨0, by omega, c, by grind, h⟩
/-- waiting time: bound on the mean duration until the next active time -/
def tau (a : Nat) (c : G) : Nat :=
  if vt a c = 0 then 0 else if vt a c = a then 2*a+4 else vt a c + a + 3
theorem tau_le (a : Nat) (c : G) : tau a c ≤ 2*a+4 := by
  unfold tau; have := vt_le a c; (repeat' split) <;> omega
theorem tau_lt {a n : Nat} {c : G} (h : Val n c) (hn : n < a) : tau a c = if n = 0 then 0 else n+a+3 := by
  unfold tau; rw [vt_lt a n c hn h]; (repeat' split) <;> omega
theorem tau_ge {a : Nat} {c : G} (h : ValGe a c) (ha : 0 < a) : tau a c = 2*a+4 := by
  unfold tau; rw [vt_ge a c h]; (repeat' split) <;> omega

theorem pow3m (m : Nat) : ∃ q : G, (3:G)^m = 1 + p^3*q ∨ (3:G)^m = -1 + p^3*q := by
  obtain ⟨h, q, hq⟩ := pow3' m
  rcases h with h | h <;> rw [h] at hq
  · exact ⟨q, .inl hq⟩
  · exact ⟨q, .inr hq⟩
def d3 (z : G) : G := halve (halve (halve z))
/-- the next two digits choose one of the four units -/
theorem units4 (F : G → Nat) (m : Nat) {v : G} (h : ¬ Even v) :
    F (u v) + F (u (v + 3^m*p)) + F (u (v + 3^m*p^2)) + F (u (v + 3^m*(p+p^2))) =
    F 1 + F (-1) + F ⟨0,1⟩ + F ⟨0,-1⟩ := by
  obtain ⟨t, ht⟩ := odd_form v h
  have hu := u_isU v
  generalize u v = e at *; subst ht
  obtain ⟨q, hq⟩ := pow3m m
  have key : ∀ x : G, ∀ s : G, s = 1 ∨ s = -1 → (3:G)^m = s + p^3*q → ∀ f, IsU f → (e + s*x = f + p^3*d3 (e + s*x - f)) →
      u (e + p^3*t + 3^m*x) = f := by
    intro x s _ h3 f hf hy
    generalize d3 (e + s*x - f) = y at hy
    have : e + p^3*t + 3^m*x = f + p^3*(y + t + q*x) := by
      rw [h3, show f + p^3*(y+t+q*x) = (f + p^3*y) + p^3*(t+q*x) by grind, ← hy]; grind
    rw [this]; exact u_spec _ hf
  rcases hq with hq | hq <;>
  · have k1 := key p _ (by simp) hq
    have k2 := key (p^2) _ (by simp) hq
    have k3 := key (p+p^2) _ (by simp) hq
    clear key hq
    rcases hu with h|h|h|h <;> subst h
    all_goals
      first
      | rw [k1 ⟨0,1⟩ (by decide) (by decide)]
      | rw [k1 ⟨0,-1⟩ (by decide) (by decide)]
      | rw [k1 1 (by decide) (by decide)]
      | rw [k1 (-1) (by decide) (by decide)]
    all_goals
      first
      | rw [k2 ⟨0,1⟩ (by decide) (by decide)]
      | rw [k2 ⟨0,-1⟩ (by decide) (by decide)]
      | rw [k2 1 (by decide) (by decide)]
      | rw [k2 (-1) (by decide) (by decide)]
    all_goals
      first
      | rw [k3 ⟨0,1⟩ (by decide) (by decide)]
      | rw [k3 ⟨0,-1⟩ (by decide) (by decide)]
      | rw [k3 1 (by decide) (by decide)]
      | rw [k3 (-1) (by decide) (by decide)]
    all_goals omega
theorem units4' (F : G → Nat) {e : G} (h : IsU e) :
    F e + F (-e) + F (⟨0,1⟩*e) + F (-(⟨0,1⟩*e)) = F 1 + F (-1) + F ⟨0,1⟩ + F ⟨0,-1⟩ := by
  rcases h with h|h|h|h <;> subst h
  · rw [show (⟨0,1⟩:G)*1 = ⟨0,1⟩ by decide, show -(⟨0,1⟩:G) = ⟨0,-1⟩ by decide]
  · rw [show (⟨0,1⟩:G)*(-1) = ⟨0,-1⟩ by decide, show -(⟨0,-1⟩:G) = ⟨0,1⟩ by decide, show -(-1:G) = 1 by decide]; omega
  · rw [show (⟨0,1⟩:G)*⟨0,1⟩ = -1 by decide, show -(⟨0,1⟩:G) = ⟨0,-1⟩ by decide, show -(-1:G) = 1 by decide]; omega
  · rw [show (⟨0,1⟩:G)*⟨0,-1⟩ = 1 by decide, show -(⟨0,-1⟩:G) = ⟨0,1⟩ by decide]; omega

theorem d3_p {c z : G} (h : p^3*c = z) : d3 z = c := by
  subst h; unfold d3; rw [show p^3*c = p*(p*(p*c)) by grind, dim_p, dim_p, dim_p]

/-- **clock**: on average, one free step while waiting makes tau decrease by its duration -/
theorem clock (a n m : Nat) (x y c : G) (ha : 4 ≤ a) (hg : Val a ((-1:G)^n - 3^n)) (hx : ¬ Even x)
    (hy : y = 3^n*x + c) (hc : Even c) :
    4*tau a (halve c) + (tau a (half3 y - 3^n*half3 x)
      + tau a (half3 (y + 3^n*(3^m*p)) - 3^n*half3 (x + 3^m*p))
      + tau a (half3 (y + 3^n*(3^m*p^2)) - 3^n*half3 (x + 3^m*p^2))
      + tau a (half3 (y + 3^n*(3^m*(p+p^2))) - 3^n*half3 (x + 3^m*(p+p^2)))) + 16 ≤ 8*tau a c := by
  -- the new c as a function of the unit
  have odd1 : ∀ w : G, ¬ Even (x + 3^m*(p*w)) := fun w => by
    rw [show x + 3^m*(p*w) = x + p*(3^m*w) by grind]; exact odd_shift hx _
  have sh : ∀ w : G, y + 3^n*(3^m*(p*w)) = 3^n*(x + 3^m*(p*w)) + c := fun w => by rw [hy]; grind
  have sum_units : ∀ F : G → Nat, (∀ x', ¬ Even x' → tau a (half3 (3^n*x' + c) - 3^n*half3 x') = F (u x')) →
      (tau a (half3 y - 3^n*half3 x)
      + tau a (half3 (y + 3^n*(3^m*p)) - 3^n*half3 (x + 3^m*p))
      + tau a (half3 (y + 3^n*(3^m*p^2)) - 3^n*half3 (x + 3^m*p^2))
      + tau a (half3 (y + 3^n*(3^m*(p+p^2))) - 3^n*half3 (x + 3^m*(p+p^2)))) = F 1 + F (-1) + F ⟨0,1⟩ + F ⟨0,-1⟩ := by
    intro F hF
    have e1 : p = p*1 := by decide
    have e2 : p^2 = p*p := by decide
    have e3 : p + p^2 = p*(1+p) := by decide
    have h1 := sh 1; have h2 := sh p; have h3 := sh (1+p)
    have o1 := odd1 1; have o2 := odd1 p; have o3 := odd1 (1+p)
    rw [← e1] at h1 o1; rw [← e2] at h2 o2; rw [← e3] at h3 o3
    rw [h1, h2, h3, hF _ o1, hF _ o2, hF _ o3, hy, hF _ hx]
    exact units4 F m hx
  obtain ⟨c1, rfl⟩ := (even_iff c).1 hc
  rw [dim_p]
  have T := tau_le a
  rcases val_cases a (p*c1) with hv | ⟨w, hw, hv⟩
  · -- v(c) ≥ a
    rw [tau_ge hv (by omega)]
    have h3 : ValGe 3 (p*c1) := by
      obtain ⟨s, hs⟩ := hv
      obtain ⟨b, rfl⟩ : ∃ b, a = b+3 := ⟨a-3, by omega⟩
      exact ⟨p^b*s, by rw [hs]; grind⟩
    have hF : ∀ x', ¬ Even x' → tau a (half3 (3^n*x' + p*c1) - 3^n*half3 x') =
        (fun e => tau a (d3 (3*(p*c1) + ((-1)^n - 3^n)*e))) (u x') := by
      intro x' hx'
      obtain ⟨x1, y1, h1, h2, h4⟩ := bridge3 n x' (p*c1) hx' h3
      have hm := half3_spec hx'
      have hm2 := half3_spec (clock2_a n x' _ hx' h3).1
      have : half3 x' = x1 := by have := h1.trans hm.symm; rw [← d3_p h1, d3_p hm]
      have h5 : half3 (3^n*x' + p*c1) = y1 := by rw [← d3_p h2, d3_p hm2]
      simp only; rw [this, h5, d3_p h4]
    rw [sum_units (fun e => tau a (d3 (3*(p*c1) + ((-1)^n - 3^n)*e))) hF]
    rcases val_cases (a+1) (p*c1) with hv1 | ⟨w, hw, hv1⟩
    · have hU : ∀ e, IsU e → tau a (d3 (3*(p*c1) + ((-1)^n - 3^n)*e)) ≤ 2*a := by
        intro e he
        obtain ⟨c', h1, h2⟩ := clock3_gt a _ _ e hg (by omega) he hv1
        rw [d3_p h1, tau_lt h2 (by omega)]; split <;> omega
      have := hU 1 (by decide); have := hU (-1) (by decide); have := hU ⟨0,1⟩ (by decide); have := hU ⟨0,-1⟩ (by decide)
      have := T c1
      omega
    · have hwa : w = a := by
        have := vt_ge a _ hv
        by_cases h : w < a
        · rw [vt_lt a w _ h hv1] at this; exact this
        · omega
      subst hwa
      obtain ⟨u0, hu0, ⟨_, a1, b1⟩, ⟨_, a2, b2⟩, ⟨_, a3, b3⟩, ⟨_, a4, b4⟩⟩ := clock3_eq w _ _ hg (by omega) hv1
      rw [← units4' (fun e => tau w (d3 (3*(p*c1) + ((-1)^n - 3^n)*e))) hu0]
      rw [d3_p a1, d3_p a2, d3_p a3, d3_p a4, tau_lt b2 (by omega), tau_lt b3 (by omega), tau_lt b4 (by omega)]
      have h5 : Val (w-1) c1 := by
        obtain ⟨s, hs, ho⟩ := hv1
        obtain ⟨b, rfl⟩ : ∃ b, w = b+1 := ⟨w-1, by omega⟩
        exact ⟨s, p_cancel (by rw [hs]; simp; grind), ho⟩
      rw [tau_lt h5 (by omega)]
      rename_i c' _ _ _
      have := T c'
      repeat' split
      all_goals omega
  · have hw0 : w ≠ 0 := by
      rintro rfl; obtain ⟨s, hs, ho⟩ := hv
      apply ho; rw [show s = p*c1 by rw [hs]; grind]; exact even_yes _
    have h5 : Val (w-1) c1 := by
      obtain ⟨s, hs, ho⟩ := hv
      obtain ⟨b, rfl⟩ : ∃ b, w = b+1 := ⟨w-1, by omega⟩
      exact ⟨s, p_cancel (by rw [hs]; simp; grind), ho⟩
    rw [tau_lt hv hw, tau_lt h5 (by omega), if_neg hw0]
    by_cases h1 : w = 1
    · subst h1
      have t1 := T (half3 y - 3^n*half3 x)
      have t2 := T (half3 (y + 3^n*(3^m*p)) - 3^n*half3 (x + 3^m*p))
      have t3 := T (half3 (y + 3^n*(3^m*p^2)) - 3^n*half3 (x + 3^m*p^2))
      have t4 := T (half3 (y + 3^n*(3^m*(p+p^2))) - 3^n*half3 (x + 3^m*(p+p^2)))
      simp only [Nat.sub_self, if_true]; omega
    by_cases h2 : w = 2
    · subst h2
      have hF : ∀ x', ¬ Even x' → tau a (half3 (3^n*x' + p*c1) - 3^n*half3 x') =
          (fun e => tau a (d3 (3*(p*c1) - ((-1)^n + 3^n)*e))) (u x') := by
        intro x' hx'
        obtain ⟨x1, y1, h1, h2, h4⟩ := bridge4 n x' (p*c1) hx' hv
        have hm := half3_spec hx'
        have hm2 := half3_spec (clock2_b n x' _ hx' hv).1
        have : half3 x' = x1 := by rw [← d3_p h1, d3_p hm]
        have h5 : half3 (3^n*x' + p*c1) = y1 := by rw [← d3_p h2, d3_p hm2]
        simp only; rw [this, h5, d3_p h4]
      rw [sum_units (fun e => tau a (d3 (3*(p*c1) - ((-1)^n + 3^n)*e))) hF]
      obtain ⟨u0, hu0, ⟨_, a1, b1⟩, ⟨_, a2, b2⟩, ⟨_, a3, b3⟩, ⟨_, a4, b4⟩⟩ := clock4 n _ hv
      rw [← units4' (fun e => tau a (d3 (3*(p*c1) - ((-1)^n + 3^n)*e))) hu0]
      rw [d3_p a1, d3_p a2, d3_p a3, d3_p a4, tau_lt b2 (by omega), tau_lt b3 (by omega), tau_lt b4 (by omega)]
      rename_i c' _ _ _
      have := T c'
      simp; omega
    · have h3 : ValGe 3 (p*c1) := by
        obtain ⟨s, hs, _⟩ := hv
        obtain ⟨b, rfl⟩ : ∃ b, w = b+3 := ⟨w-3, by omega⟩
        exact ⟨p^b*s, by rw [hs]; grind⟩
      have hF : ∀ x', ¬ Even x' → tau a (half3 (3^n*x' + p*c1) - 3^n*half3 x') =
          (fun _ => if w - 3 = 0 then 0 else w-3+a+3) (u x') := by
        intro x' hx'
        obtain ⟨x1, y1, h1, h2, h4⟩ := bridge3 n x' (p*c1) hx' h3
        have hm := half3_spec hx'
        have hm2 := half3_spec (clock2_a n x' _ hx' h3).1
        have : half3 x' = x1 := by rw [← d3_p h1, d3_p hm]
        have h5 : half3 (3^n*x' + p*c1) = y1 := by rw [← d3_p h2, d3_p hm2]
        obtain ⟨c', h6, h7⟩ := clock3_lt a w _ _ (u x') hg hv (by omega) hw
        rw [this, h5, ClockStep.unique h4 h6, tau_lt h7 (by omega)]
      rw [sum_units (fun _ => if w - 3 = 0 then 0 else w-3+a+3) hF]
      repeat' split
      all_goals omega

/-- a = v((-1)^n - 3^n) for n ≥ 1 -/
theorem ex_a (n : Nat) (hn : 1 ≤ n) : ∃ a, 4 ≤ a ∧ a ≤ 2*n+2 ∧ Val a ((-1:G)^n - 3^n) := by
  have factor_two : ∀ n, 1 ≤ n → ∃ j q, q % 2 = 1 ∧ n = 2^j*q := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases h : n % 2 = 1
      · exact ⟨0, n, h, by simp⟩
      · obtain ⟨j, q, h1, h2⟩ := ih (n/2) (by omega) (by omega)
        exact ⟨j+1, q, h1, by rw [Nat.pow_succ]; have : n = n/2*2 := by omega
                              rw [this, h2]; grind⟩
  obtain ⟨j, q, hq, hk⟩ := factor_two n hn
  cases j with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by simp at hk; omega⟩
    exact ⟨4, by omega, by omega, clock1_odd m⟩
  | succ j =>
    refine ⟨4+2*(j+1), by omega, ?_, clock1_even (j+1) n q (by omega) hq hk⟩
    have : j < 2^j := Nat.lt_two_pow_self
    have h2 : 2^(j+1) ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.pow_succ] at h2; omega
end G

/-! ### The function W that decreases on average -/
namespace Fz
/-- 0.98^n -/
def R : Nat → Rat
  | 0 => 1
  | n+1 => 98/100 * R n
theorem R_pos (n : Nat) : 0 < R n ∧ R n ≤ 1 := by
  induction n with
  | zero => simp only [R]; grind
  | succ n ih => simp only [R]; grind
def nR (n : Nat) : Rat := (n:Rat) * R n
theorem nR_succ (n : Nat) : nR (n+1) = 98/100 * nR n + 98/100 * R n := by
  have e : ((n+1:Nat):Rat) = (n:Rat)+1 := by grind
  unfold nR; rw [e]; simp only [R]; grind
theorem nR_nn (n : Nat) : 0 ≤ nR n := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le n) (Rat.le_of_lt (R_pos n).1)
/-- level part: concave, grows at least like n -/
def gg (n : Nat) : Rat := n + 3400000 - (17000*nR n + 3400000*R n)
theorem gg_ge (n : Nat) : (n:Rat) ≤ gg n := by
  have : 17000*nR n + 3400000*R n ≤ 3400000 := by
    induction n with
    | zero => simp only [nR, R]; grind
    | succ n ih => rw [nR_succ]; simp only [R]; have := nR_nn n; have := R_pos n; grind
  unfold gg; grind
theorem gg_nn (n : Nat) : 0 ≤ gg n := by
  have := gg_ge n; have : (0:Rat) ≤ (n:Rat) := by exact_mod_cast Nat.zero_le n
  grind
/-- cost per digit -/
def N (i : Nat) : Rat := 2/5 * R i
/-- bound on the cost of waiting at levels i, i+1 -/
def E (i : Nat) : Rat := 2/5 * (4*nR i + 12*R i)
def F1 (a b : Nat) : Rat := 3/4*gg a + 1/4*gg b + 7/2*N (min a b) + E (min a b)
def F2 (a b : Nat) : Rat := 1/2*gg a + 1/2*gg b + 5*N (min a b) + E (min a b)
theorem F_nn (a b : Nat) : 0 ≤ F1 a b ∧ 0 ≤ F2 a b ∧ 0 ≤ N (min a b) := by
  have := gg_nn a; have := gg_nn b; have := R_pos (min a b); have := nR_nn (min a b)
  unfold F1 F2 E N; grind
/-- active step at level n+1 -/
theorem att (n : Nat) (P Q : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    F2 n (n+1) + F2 (n+2) (n+1) + (55/100*(7072/10000*(3*P+1)) + 7072/10000*Q)*R n
      + (7072/10000*P + 55/100*(7072/10000*(3*Q+1)))*R (n+2) ≤ 2*(gg (n+1) + (P+Q)*R (n+1)) := by
  have e : ((n+1:Nat):Rat) = (n:Rat)+1 := by grind
  have e2 : ((n+2:Nat):Rat) = (n:Rat)+2 := by grind
  unfold F2 E N gg
  rw [show min n (n+1) = n by omega, show min (n+2) (n+1) = n+1 by omega, nR_succ (n+1), nR_succ n, e, e2]
  simp only [R]
  have h1 := R_pos n; have h2 := nR_nn n
  have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
  have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
  generalize R n = r at *; generalize nR n = s at *; generalize (n:Rat) = x at *
  grind
/-- threshold -/
def us : Rat := 3000000
/-- active step at level 0 -/
theorem att0 (P Q : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : us ≤ P + Q) :
    F2 1 0 + F2 1 0 + (55/100*(7072/10000*(3*P+1)) + 7072/10000*Q)*R 1
      + (7072/10000*P + 55/100*(7072/10000*(3*Q+1)))*R 1 ≤ 2*(gg 0 + (P+Q)*R 0) := by
  unfold F2 E N gg us at *
  rw [show min 1 0 = 0 by omega, nR_succ 0]
  simp only [R, nR]
  grind
/-- two orbits: one with two pending divisions (P), the other one free (Q) -/
theorem f2 (a b : Nat) (hab : b = a+1 ∨ a = b+1) (P Q : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    F1 a b + F1 b a + N (min b a) + (74/100*(7072/10000*P) + 7072/10000*Q)*R a
      + (74/100*(7072/10000*P) + 55/100*(7072/10000*(3*Q+1)))*R b ≤ 2*(F2 a b + (55/100*P+Q)*R a) := by
  rcases hab with rfl | rfl
  · unfold F1 F2 E N
    rw [show min a (a+1) = a by omega, show min (a+1) a = a by omega]
    simp only [R]
    have h1 := R_pos a; have h2 := nR_nn a
    have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
    have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
    grind
  · unfold F1 F2 E N
    rw [show min b (b+1) = b by omega, show min (b+1) b = b by omega]
    simp only [R]
    have h1 := R_pos b; have h2 := nR_nn b
    have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
    have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
    grind
/-- one pending division (P), the other one free (Q) -/
theorem f1 (a b : Nat) (hab : b = a+1 ∨ a = b+1) (P Q C : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hC : C ≤ 2/5*(4*nR a + 8*R a)) :
    gg a + C + F2 b a + (7072/10000*P + 7072/10000*Q)*R a
      + (7072/10000*P + 55/100*(7072/10000*(3*Q+1)))*R b ≤ 2*(F1 a b + (74/100*P+Q)*R a) := by
  rcases hab with rfl | rfl
  · unfold F1 F2 E N
    rw [show min a (a+1) = a by omega, show min (a+1) a = a by omega]
    simp only [R]
    have h1 := R_pos a; have h2 := nR_nn a
    have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
    have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
    grind
  · rw [nR_succ] at hC
    unfold F1 F2 E N
    rw [show min b (b+1) = b by omega, show min (b+1) b = b by omega]
    simp only [R] at *
    have h1 := R_pos b; have h2 := nR_nn b
    have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
    have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
    grind
/-- waiting at level n ≠ 0: count with the cost per digit -/
theorem wait_ineq (n : Nat) (P Q : Rat) (t0 t1 t2 : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : 4*t1 + t2 + 16 ≤ 8*t0) :
    (7072/10000*P + 7072/10000*Q)*R n + N n*t1
     + (4*((7072/10000*(7072/10000*(7072/10000*(3*P+1))) + 7072/10000*(7072/10000*(7072/10000*(3*Q+1))))*R n) + N n*t2)/4
      ≤ 2*((P+Q)*R n + N n*t0) := by
  have h1 := R_pos n
  have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
  have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
  have h5 := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt h1.1)
  unfold N; grind
end Fz

namespace G
open Classical
/-- a = v((-1)^n - 3^n) -/
noncomputable def av (n : Nat) : Nat := if h : 1 ≤ n then (ex_a n h).choose else 0
theorem av_spec (n : Nat) (h : 1 ≤ n) : 4 ≤ av n ∧ av n ≤ 2*n+2 ∧ Val (av n) ((-1:G)^n - 3^n) := by
  unfold av; rw [dif_pos h]; exact (ex_a n h).choose_spec
/-- distance between the numbers of multiplications -/
def lv (m m' : Nat) : Nat := (m-m')+(m'-m)
theorem lv_sym (m m' : Nat) : lv m m' = lv m' m := by unfold lv; omega
def wt (r : Nat) : Rat := if r = 0 then 1 else if r = 1 then 74/100 else 55/100
def sc (o o' : Orb) : G := if o.m ≤ o'.m then o'.v - 3^(o'.m-o.m)*o.v else o.v - 3^(o.m-o'.m)*o'.v
noncomputable def clk (o o' : Orb) : Rat :=
  if lv o.m o'.m = 0 then 0 else Fz.N (lv o.m o'.m) * (tau (av (lv o.m o'.m)) (sc o o') : Nat)
noncomputable def W0 (o o' : Orb) : Rat :=
  (wt o.r*o.P + wt o'.r*o'.P) * Fz.R (lv o.m o'.m) +
  (if o.r = 0 then
    (if o'.r = 0 then Fz.gg (lv o.m o'.m) + clk o o'
     else if o'.r = 1 then Fz.F1 (lv o.m o'.m) (lv (o.m+1) o'.m)
     else Fz.F2 (lv o.m o'.m) (lv (o.m+1) o'.m))
  else if o'.r = 0 then
    (if o.r = 1 then Fz.F1 (lv o.m o'.m) (lv o.m (o'.m+1)) else Fz.F2 (lv o.m o'.m) (lv o.m (o'.m+1)))
  else if o.r = o'.r then 0
  else if o.r = 1 then Fz.F1 (lv o.m o'.m) (lv (o.m+1) o'.m) + Fz.N (min (lv o.m o'.m) (lv (o.m+1) o'.m))
  else Fz.F1 (lv o.m o'.m) (lv o.m (o'.m+1)) + Fz.N (min (lv o.m o'.m) (lv o.m (o'.m+1))))
theorem clk_sym (o o' : Orb) : clk o o' = clk o' o := by
  unfold clk; rw [lv_sym o'.m o.m]
  split
  · rfl
  · rename_i h
    have : sc o o' = sc o' o := by
      unfold sc; unfold lv at h
      by_cases h1 : o.m ≤ o'.m
      · rw [if_pos h1, if_neg (by omega)]
      · rw [if_neg h1, if_pos (by omega)]
    rw [this]
theorem W0_sym (o o' : Orb) (h : o.r ≤ 2) (h' : o'.r ≤ 2) : W0 o o' = W0 o' o := by
  obtain ⟨v, r, m, P⟩ := o; obtain ⟨v', r', m', P'⟩ := o'
  have hc := clk_sym ⟨v, r, m, P⟩ ⟨v', r', m', P'⟩
  unfold W0; simp only at *
  rw [hc, lv_sym m m', lv_sym (m+1) m', lv_sym m (m'+1), Rat.add_comm (wt r*P)]
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have : r' = 0 ∨ r' = 1 ∨ r' = 2 := by omega
  rcases ‹r = 0 ∨ r = 1 ∨ r = 2› with rfl | rfl | rfl <;> rcases ‹r' = 0 ∨ r' = 1 ∨ r' = 2› with rfl | rfl | rfl <;> simp

/-- W on the node (t, z): for the two states in which both are busy in the same way we look ahead -/
noncomputable def W (a : G) (P : Rat) (b : G) (Q : Rat) (t : Nat) (z : G) : Rat :=
  if (orb a P z t).r = 1 ∧ (orb b Q z t).r = 1 then
    (W0 (orb a P z (t+1)) (orb b Q z (t+1)) + W0 (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)))/2
  else if (orb a P z t).r = 2 ∧ (orb b Q z t).r = 2 then
    (W0 (orb a P z (t+2)) (orb b Q z (t+2)) + W0 (orb a P (z+p^(t+1)) (t+2)) (orb b Q (z+p^(t+1)) (t+2))
     + W0 (orb a P (z+p^t) (t+2)) (orb b Q (z+p^t) (t+2))
     + W0 (orb a P (z+p^t+p^(t+1)) (t+2)) (orb b Q (z+p^t+p^(t+1)) (t+2)))/4
  else W0 (orb a P z t) (orb b Q z t)
theorem orb_r2 (a : G) (P : Rat) (z : G) (t : Nat) : (orb a P z t).r ≤ 2 := by
  rcases orb_r a P z t with h | h | h <;> omega
theorem W_sym (a : G) (P : Rat) (b : G) (Q : Rat) (t : Nat) (z : G) : W a P b Q t z = W b Q a P t z := by
  have h := fun z t => W0_sym (orb a P z t) (orb b Q z t) (orb_r2 ..) (orb_r2 ..)
  unfold W; simp only [h, and_comm]
theorem orb_P (a : G) (P : Rat) (hP : 0 ≤ P) (z : G) (t : Nat) : 0 ≤ (orb a P z t).P := by
  induction t with
  | zero => exact hP
  | succ t ih => 
    simp only [orb]; generalize orb a P z t = o at *
    unfold stp κ; split <;> split <;> simp only <;> grind
theorem N_nn (n : Nat) : 0 ≤ Fz.N n := by unfold Fz.N; have := Fz.R_pos n; grind
theorem clk_nn (o o' : Orb) : 0 ≤ clk o o' := by
  unfold clk; split
  · grind
  · exact Rat.mul_nonneg (N_nn _) (by exact_mod_cast Nat.zero_le _)
theorem clk_le (o o' : Orb) : clk o o' ≤ 2/5*(4*Fz.nR (lv o.m o'.m) + 8*Fz.R (lv o.m o'.m)) := by
  have h1 := Fz.R_pos (lv o.m o'.m); have h2 := Fz.nR_nn (lv o.m o'.m)
  unfold clk; split
  · grind
  · rename_i h
    have h3 := (av_spec (lv o.m o'.m) (by omega)).2.1
    have h4 := tau_le (av (lv o.m o'.m)) (sc o o')
    have h5 : tau (av (lv o.m o'.m)) (sc o o') ≤ 4*(lv o.m o'.m) + 8 := by omega
    generalize tau (av (lv o.m o'.m)) (sc o o') = x at *
    generalize lv o.m o'.m = n at *
    have h6 : (x:Rat) ≤ ((4*n+8:Nat):Rat) := by exact_mod_cast h5
    have h7 : ((4*n+8:Nat):Rat) = 4*(n:Rat)+8 := by grind
    rw [h7] at h6
    have := Rat.mul_le_mul_of_nonneg_left h6 (N_nn n)
    unfold Fz.N Fz.nR at *; grind
theorem W0_nn (o o' : Orb) (_ : 0 ≤ o.P) (_ : 0 ≤ o'.P) :
    (wt o.r*o.P + wt o'.r*o'.P) * Fz.R (lv o.m o'.m) ≤ W0 o o' := by
  have hc := clk_nn o o'
  have hg := Fz.gg_nn (lv o.m o'.m)
  have h1 := Fz.F_nn (lv o.m o'.m) (lv (o.m+1) o'.m)
  have h2 := Fz.F_nn (lv o.m o'.m) (lv o.m (o'.m+1))
  unfold W0
  repeat' split
  all_goals grind

theorem orb_free {a : G} {P : Rat} {z : G} {t : Nat} (h : (orb a P z t).r = 0) (s : G) :
    orb a P (z+p^t*s) t = ⟨(orb a P z t).v + 3^(orb a P z t).m*s, 0, (orb a P z t).m, (orb a P z t).P⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := orb_shift a P z t s
  rcases h4 with h4 | h4 | h4
  · cases ho : orb a P (z+p^t*s) t with
    | mk v r m P' => rw [ho] at h1 h2 h3 h4; simp only at *; rw [h4.2, h3, h2, h1, h]
  · omega
  · omega
theorem orb_rmP (a : G) (P : Rat) (z : G) (t : Nat) (s : G) :
    (orb a P (z+p^t*s) t).r = (orb a P z t).r ∧ (orb a P (z+p^t*s) t).m = (orb a P z t).m ∧
    (orb a P (z+p^t*s) t).P = (orb a P z t).P :=
  let h := orb_shift a P z t s; ⟨h.1, h.2.1, h.2.2.1⟩
theorem flip {v : G} (m : Nat) : Even (v + 3^m*1) ↔ ¬ Even v := by
  obtain ⟨q, h | h⟩ := pow3m m <;> rw [h]
  · rw [show v + (1+p^3*q)*1 = v + 1 + p*(p^2*q) by grind]; unfold Even; simp; omega
  · rw [show v + (-1+p^3*q)*1 = v + -1 + p*(p^2*q) by grind]; unfold Even; simp; omega

/-- step when both are busy in the same way -/
theorem sup22 {a b : G} {P Q : Rat} {t : Nat} {z : G} (h : (orb a P z t).r = 2) (h' : (orb b Q z t).r = 2) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) = 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have r1 : (orb a P z (t+1)).r = 1 := by simp [orb, stp, h]
  have r2 : (orb b Q z (t+1)).r = 1 := by simp [orb, stp, h']
  have r3 : (orb a P (z+p^t) (t+1)).r = 1 := by simp [orb, stp, e, (orb_rmP a P z t 1).1, h]
  have r4 : (orb b Q (z+p^t) (t+1)).r = 1 := by simp [orb, stp, e, (orb_rmP b Q z t 1).1, h']
  unfold W; simp only [h, h', r1, r2, r3, r4]
  simp; grind
theorem W_free {a b : G} {P Q : Rat} {t : Nat} {z : G} 
    (h : (orb a P z t).r = 0 ∨ (orb b Q z t).r = 0 ∨ (orb a P z t).r ≠ (orb b Q z t).r) : W a P b Q t z = W0 (orb a P z t) (orb b Q z t) := by
  unfold W; rw [if_neg (by omega), if_neg (by omega)]
theorem sup11 {a b : G} {P Q : Rat} {t : Nat} {z : G} (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 1) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) = 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have r1 : (orb a P z (t+1)).r = 0 := by simp [orb, stp, h]
  have r3 : (orb a P (z+p^t) (t+1)).r = 0 := by simp [orb, stp, e, (orb_rmP a P z t 1).1, h]
  rw [W_free (.inl r1), W_free (.inl r3)]
  unfold W; rw [if_pos ⟨h, h'⟩]; grind

theorem lv_cases (m m' : Nat) : lv m (m'+1) = lv m m' + 1 ∨ lv m m' = lv m (m'+1) + 1 := by unfold lv; omega
theorem lv_ss (m m' : Nat) : lv (m+1) (m'+1) = lv m m' := by unfold lv; omega

/-- the first has 2 pending divisions, the second is free -/
theorem sup20 {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (orb a P z t).r = 2) (h' : (orb b Q z t).r = 0) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have p1 := orb_P a P hP z t; have p2 := orb_P b Q hQ z t
  have f := orb_free h' 1
  have g := orb_rmP a P z t 1
  rw [← e] at f g
  rw [W_free (z := z) (t := t) (by omega)]
  have key : ∀ ζ v, (orb a P ζ t).r = 2 → (orb a P ζ t).m = (orb a P z t).m → (orb a P ζ t).P = (orb a P z t).P →
      orb b Q ζ t = ⟨v, 0, (orb b Q z t).m, (orb b Q z t).P⟩ →
      W a P b Q (t+1) ζ = if Even v then 
        Fz.F1 (lv (orb a P z t).m (orb b Q z t).m) (lv (orb a P z t).m ((orb b Q z t).m+1)) + 
        (74/100*(7072/10000*(orb a P z t).P) + 7072/10000*(orb b Q z t).P)*Fz.R (lv (orb a P z t).m (orb b Q z t).m)
      else Fz.F1 (lv (orb a P z t).m ((orb b Q z t).m+1)) (lv (orb a P z t).m (orb b Q z t).m) +
        Fz.N (min (lv (orb a P z t).m ((orb b Q z t).m+1)) (lv (orb a P z t).m (orb b Q z t).m)) +
        (74/100*(7072/10000*(orb a P z t).P) + 55/100*(7072/10000*(3*(orb b Q z t).P+1)))*Fz.R (lv (orb a P z t).m ((orb b Q z t).m+1)) := by
    intro ζ v h1 h2 h3 h4
    by_cases hv : Even v
    · rw [if_pos hv, W_free (by simp [orb, h4, stp, hv])]
      simp [W0, orb, stp, h1, h2, h3, h4, hv, wt, κ]; grind
    · rw [if_neg hv, W_free (by simp [orb, h4, stp, hv, h1])]
      simp [W0, orb, stp, h1, h2, h3, h4, hv, wt, κ, lv_ss]; grind
  have k1 := key z (orb b Q z t).v h rfl rfl (by cases ho : orb b Q z t; rw [ho] at h'; simp only at h'; rw [h'])
  have k2 := key (z+p^t) _ (by omega) g.2.1 g.2.2 f
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  have m := Fz.f2 _ _ (lv_cases (orb a P z t).m (orb b Q z t).m) _ _ p1 p2
  have w0 : W0 (orb a P z t) (orb b Q z t) = Fz.F2 (lv (orb a P z t).m (orb b Q z t).m) (lv (orb a P z t).m ((orb b Q z t).m+1))
     + (55/100*(orb a P z t).P + (orb b Q z t).P)*Fz.R (lv (orb a P z t).m (orb b Q z t).m) := by
    simp [W0, h, h', wt]; grind
  rw [k1, k2, w0]
  by_cases hv : Even (orb b Q z t).v
  · rw [if_pos hv, if_neg (fun h => fl.1 h hv)]; grind
  · rw [if_neg hv, if_pos (fl.2 hv)]; grind

/-- the first has 1 pending division, the second is free -/
theorem sup10 {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 0) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have p1 := orb_P a P hP z t; have p2 := orb_P b Q hQ z t
  have f := orb_free h' 1
  have g := orb_rmP a P z t 1
  rw [← e] at f g
  rw [W_free (z := z) (t := t) (by omega)]
  have key : ∀ ζ v, (orb a P ζ t).r = 1 → (orb a P ζ t).m = (orb a P z t).m → (orb a P ζ t).P = (orb a P z t).P →
      orb b Q ζ t = ⟨v, 0, (orb b Q z t).m, (orb b Q z t).P⟩ →
      (Even v → ∃ C, C ≤ 2/5*(4*Fz.nR (lv (orb a P z t).m (orb b Q z t).m) + 8*Fz.R (lv (orb a P z t).m (orb b Q z t).m)) ∧ 
       W a P b Q (t+1) ζ = 
        Fz.gg (lv (orb a P z t).m (orb b Q z t).m) + C + 
        (7072/10000*(orb a P z t).P + 7072/10000*(orb b Q z t).P)*Fz.R (lv (orb a P z t).m (orb b Q z t).m)) ∧
      (¬ Even v → W a P b Q (t+1) ζ = Fz.F2 (lv (orb a P z t).m ((orb b Q z t).m+1)) (lv (orb a P z t).m (orb b Q z t).m) +
        (7072/10000*(orb a P z t).P + 55/100*(7072/10000*(3*(orb b Q z t).P+1)))*Fz.R (lv (orb a P z t).m ((orb b Q z t).m+1))) := by
    intro ζ v h1 h2 h3 h4
    constructor
    · intro hv
      rw [W_free (by simp [orb, h4, stp, hv])]
      refine ⟨clk (orb a P ζ (t+1)) (orb b Q ζ (t+1)), ?_, ?_⟩
      · have := clk_le (orb a P ζ (t+1)) (orb b Q ζ (t+1))
        have e1 : (orb a P ζ (t+1)).m = (orb a P z t).m := by simp [orb, stp, h1, h2]
        have e2 : (orb b Q ζ (t+1)).m = (orb b Q z t).m := by simp [orb, stp, h4, hv]
        rwa [e1, e2] at this
      · generalize hc : clk (orb a P ζ (t+1)) (orb b Q ζ (t+1)) = C
        unfold W0; rw [hc]
        simp [orb, stp, h1, h2, h3, h4, hv, wt, κ]; grind
    · intro hv
      rw [W_free (by simp [orb, h4, stp, hv, h1])]
      simp [W0, orb, stp, h1, h2, h3, h4, hv, wt, κ, lv_ss]; grind
  have k1 := key z (orb b Q z t).v h rfl rfl (by cases ho : orb b Q z t; rw [ho] at h'; simp only at h'; rw [h'])
  have k2 := key (z+p^t) _ (by omega) g.2.1 g.2.2 f
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  have m := fun C => Fz.f1 _ _ (lv_cases (orb a P z t).m (orb b Q z t).m) _ _ C p1 p2
  have w0 : W0 (orb a P z t) (orb b Q z t) = Fz.F1 (lv (orb a P z t).m (orb b Q z t).m) (lv (orb a P z t).m ((orb b Q z t).m+1))
     + (74/100*(orb a P z t).P + (orb b Q z t).P)*Fz.R (lv (orb a P z t).m (orb b Q z t).m) := by
    simp [W0, h, h', wt]; grind
  rw [w0]
  by_cases hv : Even (orb b Q z t).v
  · obtain ⟨C, hC, k⟩ := k1.1 hv
    rw [k, k2.2 (fun h => fl.1 h hv)]; have := m C hC; grind
  · obtain ⟨C, hC, k⟩ := k2.1 (fl.2 hv)
    rw [k, k1.2 hv]; have := m C hC; grind

/-- the first has 1 pending division, the second has 2 -/
theorem sup12 {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 2) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have p1 := orb_P a P hP z t; have p2 := orb_P b Q hQ z t
  have g := orb_rmP a P z t 1
  have g' := orb_rmP b Q z t 1
  rw [← e] at g g'
  rw [W_free (z := z) (t := t) (by omega), W_free (by simp [orb, stp, h]), W_free (by simp [orb, stp, h, g.1])]
  have hn := (Fz.F_nn (lv (orb a P z t).m (orb b Q z t).m) (lv ((orb a P z t).m+1) (orb b Q z t).m)).2.2
  have r := Fz.R_pos (lv (orb a P z t).m (orb b Q z t).m)
  have q1 := Rat.mul_nonneg p1 (Rat.le_of_lt r.1)
  have q2 := Rat.mul_nonneg p2 (Rat.le_of_lt r.1)
  simp [W0, orb, stp, h, h', g.1, g.2.1, g.2.2, g'.1, g'.2.1, g'.2.2, wt, κ]
  grind
end G

namespace G
open Classical
theorem orb3 {a : G} {P : Rat} {z : G} {t : Nat} (h : (orb a P z t).r = 0) (ho : ¬ Even (orb a P z t).v) (w : G) :
    orb a P (z+p^t*(p*w)) (t+3) = ⟨half3 ((orb a P z t).v + 3^(orb a P z t).m*(p*w)), 0, (orb a P z t).m+1,
      κ*(κ*(κ*(3*(orb a P z t).P+1)))⟩ := by
  have := orb_free h (p*w)
  have h2 : ¬ Even ((orb a P z t).v + 3^(orb a P z t).m*(p*w)) := by
    rw [show (orb a P z t).v + 3^(orb a P z t).m*(p*w) = (orb a P z t).v + p*(3^(orb a P z t).m*w) by grind]
    exact odd_shift ho _
  simp [orb, this, stp, h2]

/-- value of W in a free state -/
theorem W0_free (v v' : G) (m m' : Nat) (P Q : Rat) :
    W0 ⟨v,0,m,P⟩ ⟨v',0,m',Q⟩ = (P+Q)*Fz.R (lv m m') + Fz.gg (lv m m') + clk ⟨v,0,m,P⟩ ⟨v',0,m',Q⟩ := by
  simp [W0, wt]; grind
theorem clk_pos (v v' : G) (m n : Nat) (P Q : Rat) (hn : 1 ≤ n) :
    clk ⟨v,0,m,P⟩ ⟨v',0,m+n,Q⟩ = Fz.N n * (tau (av n) (v' - 3^n*v) : Nat) := by
  have : lv m (m+n) = n := by unfold lv; omega
  unfold clk sc; simp only [this]; rw [if_neg (by omega), if_pos (by omega), show m+n-m = n by omega]
theorem clk_0 (v v' : G) (m : Nat) (P Q : Rat) :
    clk ⟨v,0,m,P⟩ ⟨v',0,m,Q⟩ = 0 := by simp [clk, lv]
theorem mk_eta {o : Orb} (h : o.r = 0) : o = ⟨o.v, 0, o.m, o.P⟩ := by cases o; simp at h; simp [h]

/-- even children: node ζ -/
theorem childP {a b : G} {P Q : Rat} {t : Nat} {ζ : G} (h : (orb a P ζ t).r = 0) (h' : (orb b Q ζ t).r = 0)
    (e : Even (orb a P ζ t).v) (e' : Even (orb b Q ζ t).v) :
    W a P b Q (t+1) ζ = W0 ⟨halve (orb a P ζ t).v, 0, (orb a P ζ t).m, κ*(orb a P ζ t).P⟩
      ⟨halve (orb b Q ζ t).v, 0, (orb b Q ζ t).m, κ*(orb b Q ζ t).P⟩ := by
  rw [W_free (by simp [orb, stp, h, e])]; simp [orb, stp, h, h', e, e']
noncomputable def ram (x y : G) (m m' : Nat) (P Q : Rat) (w : G) : Rat :=
  W0 ⟨half3 (x + 3^m*w), 0, m+1, κ*(κ*(κ*(3*P+1)))⟩ ⟨half3 (y + 3^m'*w), 0, m'+1, κ*(κ*(κ*(3*Q+1)))⟩
theorem childD {a b : G} {P Q : Rat} {t : Nat} {ζ : G} (h : (orb a P ζ t).r = 0) (h' : (orb b Q ζ t).r = 0)
    (e : ¬ Even (orb a P ζ t).v) (e' : ¬ Even (orb b Q ζ t).v) :
    W a P b Q (t+1) ζ = (ram (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P 0
     + ram (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P (p^2)
     + ram (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P p
     + ram (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P (p+p^2))/4 := by
  have r1 : (orb a P ζ (t+1)).r = 2 := by simp [orb, stp, h, e]
  have r2 : (orb b Q ζ (t+1)).r = 2 := by simp [orb, stp, h', e']
  unfold W; rw [if_neg (by omega), if_pos ⟨r1, r2⟩]
  have e0 : ζ = ζ + p^t*(p*0) := by grind
  have e1 : ζ + p^(t+1+1) = ζ + p^t*(p*p) := by grind
  have e2 : ζ + p^(t+1) = ζ + p^t*(p*1) := by grind
  have e3 : ζ + p^(t+1) + p^(t+1+1) = ζ + p^t*(p*(1+p)) := by grind
  have a0 := orb3 h e 0; have b0 := orb3 h' e' 0
  rw [← e0] at a0 b0
  rw [show t+1+2 = t+3 by omega, e3, e1, e2, a0, b0, orb3 h e, orb3 h' e', orb3 h e, orb3 h' e', orb3 h e, orb3 h' e']
  rw [show p*(0:G) = 0 by decide, show p*p = p^2 by decide, show p*(1:G) = p by decide, show p*(1+p) = p+p^2 by decide]
  rfl

/-- same parity: (xe, ye) even and (xo, yo) odd with the same gap -/
theorem sameParity (xe ye xo yo : G) (m n : Nat) (P Q : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (he : Even xe) (he' : Even ye) (ho : ¬ Even xo)
    (hs : ye - 3^n*xe = yo - 3^n*xo) (hG : n = 0 → Fz.us ≤ P + Q) :
    W0 ⟨halve xe, 0, m, κ*P⟩ ⟨halve ye, 0, m+n, κ*Q⟩ +
    (ram xo yo m (m+n) P Q 0 + ram xo yo m (m+n) P Q (p^2) + ram xo yo m (m+n) P Q p + ram xo yo m (m+n) P Q (p+p^2))/4
     ≤ 2*W0 ⟨xe, 0, m, P⟩ ⟨ye, 0, m+n, Q⟩ ∧ clk ⟨xe, 0, m, P⟩ ⟨ye, 0, m+n, Q⟩ = clk ⟨xo, 0, m, P⟩ ⟨yo, 0, m+n, Q⟩ := by
  have L : lv m (m+n) = n := by unfold lv; omega
  have L' : lv (m+1) (m+n+1) = n := by unfold lv; omega
  unfold ram; simp only [W0_free, L, L']
  by_cases hn : n = 0
  · subst hn
    have := hG rfl
    simp only [Nat.add_zero, clk_0]
    simp only [Fz.R, Fz.us, κ] at *
    refine ⟨?_, trivial⟩
    have := Fz.gg_nn 0
    grind
  · have hn : 1 ≤ n := by omega
    obtain ⟨a1, _, a3⟩ := av_spec n hn
    have hc : Even (ye - 3^n*xe) := by
      obtain ⟨s, rfl⟩ := (even_iff _).1 he; obtain ⟨t, rfl⟩ := (even_iff _).1 he'
      exact (even_iff _).2 ⟨t - 3^n*s, by grind⟩
    have hd : halve ye - 3^n*halve xe = halve (ye - 3^n*xe) := by
      obtain ⟨s, rfl⟩ := (even_iff _).1 he; obtain ⟨t, rfl⟩ := (even_iff _).1 he'
      rw [show p*t - 3^n*(p*s) = p*(t - 3^n*s) by grind, dim_p, dim_p, dim_p]
    have k := clock (av n) n m xo yo (ye - 3^n*xe) a1 a3 ho (by rw [hs]; grind) hc
    have pp : ∀ w : G, (3:G)^(m+n)*w = 3^n*(3^m*w) := fun w => by grind
    have z0 : ∀ x : G, x + 3^m*0 = x := fun x => by grind
    have z1 : ∀ x : G, x + 3^n*(3^m*0) = x := fun x => by grind
    simp only [show m+n+1 = m+1+n by omega, clk_pos _ _ _ _ _ _ hn, hd, pp, z0, z1]
    refine ⟨?_, by rw [hs]⟩
    generalize tau (av n) (halve (ye - 3^n*xe)) = t1 at *
    generalize tau (av n) (ye - 3^n*xe) = t0 at *
    generalize tau (av n) (half3 yo - 3^n*half3 xo) = s1 at *
    generalize tau (av n) (half3 (yo + 3^n*(3^m*p)) - 3^n*half3 (xo + 3^m*p)) = s2 at *
    generalize tau (av n) (half3 (yo + 3^n*(3^m*p^2)) - 3^n*half3 (xo + 3^m*p^2)) = s3 at *
    generalize tau (av n) (half3 (yo + 3^n*(3^m*(p+p^2))) - 3^n*half3 (xo + 3^m*(p+p^2))) = s4 at *
    have k2 : ((4*t1 + (s1+s2+s3+s4) + 16 : Nat):Rat) ≤ ((8*t0:Nat):Rat) := by exact_mod_cast k
    have k3 : 4*(t1:Rat) + ((s1:Rat)+s2+s3+s4) + 16 ≤ 8*(t0:Rat) := by grind
    have := Fz.wait_ineq n P Q t0 t1 _ hP hQ k3
    unfold κ; grind

theorem childM {a b : G} {P Q : Rat} {t : Nat} {ζ : G} (h : (orb a P ζ t).r = 0) (h' : (orb b Q ζ t).r = 0)
    (e : ¬ Even (orb a P ζ t).v) (e' : Even (orb b Q ζ t).v) :
    W a P b Q (t+1) ζ = Fz.F2 (lv ((orb a P ζ t).m+1) (orb b Q ζ t).m) (lv (orb a P ζ t).m (orb b Q ζ t).m) +
      (55/100*(7072/10000*(3*(orb a P ζ t).P+1)) + 7072/10000*(orb b Q ζ t).P)*Fz.R (lv ((orb a P ζ t).m+1) (orb b Q ζ t).m) := by
  rw [W_free (by simp [orb, stp, h', e'])]; simp [W0, orb, stp, h, h', e, e', wt, κ, lv_ss]; grind

/-- both free -/
theorem sup00 {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (orb a P z t).r = 0) (h' : (orb b Q z t).r = 0) (hm : (orb a P z t).m ≤ (orb b Q z t).m)
    (hG : (orb a P z t).m = (orb b Q z t).m → Fz.us ≤ (orb a P z t).P + (orb b Q z t).P) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have p1 := orb_P a P hP z t; have p2 := orb_P b Q hQ z t
  have f := orb_free h 1; have f' := orb_free h' 1
  rw [← e] at f f'
  have s1 : (orb a P (z+p^t) t).r = 0 := by rw [f]
  have s2 : (orb b Q (z+p^t) t).r = 0 := by rw [f']
  have fl := flip (v := (orb a P z t).v) (orb a P z t).m
  have fl' := flip (v := (orb b Q z t).v) (orb b Q z t).m
  rw [W_free (z := z) (t := t) (by omega)]
  have E1 := childP (ζ := z) h h'
  have E2 := childP (ζ := z+p^t) s1 s2
  have O1 := childD (ζ := z) h h'
  have O2 := childD (ζ := z+p^t) s1 s2
  have M1 := childM (ζ := z) h h'
  have M2 := childM (ζ := z+p^t) s1 s2
  have M1' := childM (ζ := z) h' h
  have M2' := childM (ζ := z+p^t) s2 s1
  rw [f, f'] at E2 O2 M2 M2'
  have w := W0_nn (orb a P z t) (orb b Q z t) p1 p2
  have w1 := mk_eta h; have w2 := mk_eta h'
  generalize hx : (orb a P z t).v = x at *; generalize hy : (orb b Q z t).v = y at *
  generalize (orb a P z t).m = m at *; generalize (orb b Q z t).m = m' at *
  generalize (orb a P z t).P = P' at *; generalize (orb b Q z t).P = Q' at *
  obtain ⟨n, rfl⟩ : ∃ n, m' = m+n := ⟨m'-m, by omega⟩
  have hG' : n = 0 → Fz.us ≤ P'+Q' := fun h => hG (by omega)
  have hs : y - 3^n*x = (y + 3^(m+n)*1) - 3^n*(x + 3^m*1) := by grind
  rw [w1, w2]
  have L : lv m (m+n) = n := by unfold lv; omega
  -- active case
  have active : Fz.F2 (lv (m+1) (m+n)) (lv m (m+n)) + (55/100*(7072/10000*(3*P'+1)) + 7072/10000*Q')*Fz.R (lv (m+1) (m+n))
     + (Fz.F2 (lv (m+n+1) m) (lv (m+n) m) + (55/100*(7072/10000*(3*Q'+1)) + 7072/10000*P')*Fz.R (lv (m+n+1) m))
     ≤ 2*W0 ⟨x,0,m,P'⟩ ⟨y,0,m+n,Q'⟩ := by
    rw [W0_free, lv_sym (m+n) m, L]
    have c := clk_nn ⟨x,0,m,P'⟩ ⟨y,0,m+n,Q'⟩
    cases n with
    | zero =>
      rw [show lv (m+1) (m+0) = 1 by unfold lv; omega, show lv (m+0+1) m = 1 by unfold lv; omega]
      have := Fz.att0 P' Q' p1 p2 (hG' rfl); grind
    | succ n =>
      rw [show lv (m+1) (m+(n+1)) = n by unfold lv; omega, show lv (m+(n+1)+1) m = n+2 by unfold lv; omega]
      have := Fz.att n P' Q' p1 p2; grind
  by_cases hv : Even x <;> by_cases hv' : Even y
  · have nx : ¬ Even (x + 3^m*1) := fun h => fl.1 h hv
    have ny : ¬ Even (y + 3^(m+n)*1) := fun h => fl'.1 h hv'
    have k := (sameParity x y _ _ m n P' Q' p1 p2 hv hv' nx hs hG').1
    rw [E1 hv hv', O2 nx ny]; exact k
  · have nx : ¬ Even (x + 3^m*1) := fun h => fl.1 h hv
    have ny : Even (y + 3^(m+n)*1) := fl'.2 hv'
    rw [W_sym a P b Q (t+1) z, M1' hv' hv, M2 nx ny]; grind
  · have nx : Even (x + 3^m*1) := fl.2 hv
    have ny : ¬ Even (y + 3^(m+n)*1) := fun h => fl'.1 h hv'
    rw [M1 hv hv', W_sym a P b Q (t+1) (z+p^t), M2' ny nx]; exact active
  · have nx : Even (x + 3^m*1) := fl.2 hv
    have ny : Even (y + 3^(m+n)*1) := fl'.2 hv'
    have k := sameParity _ _ x y m n P' Q' p1 p2 nx ny hv hs.symm hG'
    rw [O1 hv hv', E2 nx ny]
    have k1 := k.1
    rw [W0_free (x+3^m*1), k.2, ← W0_free] at k1; rw [Rat.add_comm]; exact k1

/-- good state: both free, same level, series below the threshold -/
def Good (a : G) (P : Rat) (b : G) (Q : Rat) (t : Nat) (z : G) : Prop :=
  (orb a P z t).r = 0 ∧ (orb b Q z t).r = 0 ∧ (orb a P z t).m = (orb b Q z t).m ∧
    (orb a P z t).P + (orb b Q z t).P < Fz.us
/-- **W does not increase on average outside the good states** -/
theorem W_sup {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : ¬ Good a P b Q t z) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z := by
  have r1 := orb_r2 a P z t; have r2 := orb_r2 b Q z t
  have c1 : (orb a P z t).r = 0 ∨ (orb a P z t).r = 1 ∨ (orb a P z t).r = 2 := by omega
  have c2 : (orb b Q z t).r = 0 ∨ (orb b Q z t).r = 1 ∨ (orb b Q z t).r = 2 := by omega
  have sy := W_sym a P b Q
  rcases c1 with h | h | h <;> rcases c2 with h' | h' | h'
  · have hB' : (orb a P z t).m = (orb b Q z t).m → Fz.us ≤ (orb a P z t).P + (orb b Q z t).P := by
      intro hm; have := fun k => hB ⟨h, h', hm, k⟩; grind
    by_cases hm : (orb a P z t).m ≤ (orb b Q z t).m
    · exact sup00 hP hQ h h' hm hB'
    · rw [sy, sy, sy]; exact sup00 hQ hP h' h (by omega) (fun k => by omega)
  · rw [sy, sy, sy]; exact sup10 hQ hP h' h
  · rw [sy, sy, sy]; exact sup20 hQ hP h' h
  · exact sup10 hP hQ h h'
  · rw [sup11 h h']; exact Rat.le_refl
  · exact sup12 hP hQ h h'
  · exact sup20 hP hQ h h'
  · rw [sy, sy, sy]; exact sup12 hQ hP h' h
  · rw [sup22 h h']; exact Rat.le_refl
end G

namespace G
open Classical
/-! ### Size of the gaps (Theorem 9) -/
/-- |a|² ≤ w r² -/
def LeW (w : Rat) (a : G) (r : Rat) : Prop := ((nsq a : Int) : Rat) ≤ w*(r*r)
theorem LeW.add {w : Rat} (hw : 0 ≤ w) {a b : G} {r s : Rat} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : LeW w a r) (h2 : LeW w b s) : LeW w (a+b) (r+s) := by
  unfold LeW at *
  have e1 : ((nsq a:Int):Rat) = (a.re:Rat)*a.re + (a.im:Rat)*a.im := by simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  have e2 : ((nsq b:Int):Rat) = (b.re:Rat)*b.re + (b.im:Rat)*b.im := by simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  have e3 : ((nsq (a+b):Int):Rat) = ((a.re:Rat)+b.re)*((a.re:Rat)+b.re) + ((a.im:Rat)+b.im)*((a.im:Rat)+b.im) := by
    simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  rw [e3]; rw [e1] at h1; rw [e2] at h2
  generalize (a.re:Rat) = x at *; generalize (a.im:Rat) = y at *
  generalize (b.re:Rat) = z at *; generalize (b.im:Rat) = v at *
  have key : x*z + y*v ≤ w*(r*s) := by
    apply sq_le (Rat.mul_nonneg hw (Rat.mul_nonneg hr hs))
    have h3 := sq_nn (x*v - y*z)
    have h4 := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ z*z+v*v by have := sq_nn z; have := sq_nn v; grind)
    have h5 := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ w*(r*r) from Rat.mul_nonneg hw (sq_nn r))
    grind
  grind
def w2 : Nat → Rat
  | 0 => 1
  | n+1 => 2 * w2 n
theorem w2_pos (n : Nat) : 0 < w2 n := by
  induction n with
  | zero => simp only [w2]; grind
  | succ n ih => simp only [w2]; grind
theorem w2_cast (k : Nat) : w2 k = ((2^k:Nat):Rat) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [w2]; rw [ih, Nat.pow_succ, Rat.natCast_mul]; grind
theorem nsq_pn (n : Nat) : ((nsq (p^n) : Int):Rat) = w2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show p^(n+1) = p^n*p from rfl, nsqR_mul, ih, show nsq p = 2 by decide]; simp only [w2]; grind
/-- size of an orbit -/
def Gr (z : G) (t : Nat) (o : Orb) : Prop := ∃ (t' m' : Nat) (P' : Rat) (A : G), 0 ≤ P' ∧ p^t'*o.v = 3^m'*z + A ∧ LeW (w2 t') A P' ∧
   ((o.r = 0 ∧ t = t' ∧ o.m = m' ∧ o.P = P') ∨ (o.r = 1 ∧ ¬ Even o.v ∧ t = t'+2 ∧ o.m = m'+1 ∧ o.P = κ*(κ*(3*P'+1))) ∨
    (o.r = 2 ∧ ¬ Even o.v ∧ t = t'+1 ∧ o.m = m'+1 ∧ o.P = κ*(3*P'+1)))
theorem Gr.stp {z : G} {t : Nat} {o : Orb} (h : Gr z t o) : Gr z (t+1) (stp o) := by
  obtain ⟨v, r, m, P⟩ := o
  obtain ⟨t', m', P', A, h0, h1, h2, h3⟩ := h
  have hw := w2_pos t'
  simp only at h1 h3
  rcases h3 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, ho, rfl, rfl, rfl⟩ | ⟨rfl, ho, rfl, rfl, rfl⟩
  · by_cases hv : Even v
    · refine ⟨t+1, m, κ*P, A, by unfold κ; grind, ?_, ?_, .inl (by simp [G.stp, hv])⟩
      · obtain ⟨s, rfl⟩ := (even_iff v).1 hv
        simp only [G.stp, hv, if_true, dim_p]; rw [← h1]; grind
      · unfold LeW κ at *; simp only [w2]
        have := Rat.mul_nonneg (Rat.le_of_lt hw) (sq_nn P); grind
    · exact ⟨t, m, P, A, h0, by simp [G.stp, hv, h1], h2, .inr (.inr (by simp [G.stp, hv]))⟩
  · refine ⟨t'+3, m'+1, κ*(κ*(κ*(3*P'+1))), 3*A + p^t'*u v, by unfold κ; grind, ?_, ?_, .inl (by simp [G.stp])⟩
    · simp only [G.stp, if_true]
      have := half3_spec ho
      simp; rw [show p^(t'+3)*half3 v = p^t'*(p^3*half3 v) by grind, this,
        show p^t'*(3*v + u v) = 3*(p^t'*v) + p^t'*u v by grind, h1]; grind
    · have a1 : LeW (w2 t') (3*A) (3*P') := by
        unfold LeW at *; rw [nsqR_mul, show nsq 3 = 9 by decide]; grind
      have a2 : LeW (w2 t') (p^t'*u v) 1 := by
        unfold LeW; rw [nsqR_mul, nsq_pn]
        have : nsq (u v) = 1 := by rcases u_isU v with h|h|h|h <;> rw [h] <;> decide
        rw [this]; grind
      have a3 := LeW.add (Rat.le_of_lt hw) (by grind) (by grind) a1 a2
      unfold LeW κ at *; simp only [w2]
      have := Rat.mul_nonneg (Rat.le_of_lt hw) (sq_nn (3*P'+1)); grind
  · exact ⟨t', m', P', A, h0, by simp [G.stp, h1], h2, .inr (.inl (by simp [G.stp, ho]))⟩
theorem orb_Gr (a : G) (P : Rat) (hP : 0 ≤ P) (ha : LeW 1 a P) (z : G) (t : Nat) : Gr z t (orb a P z t) := by
  induction t with
  | zero => exact ⟨0, 0, P, a, hP, by simp only [orb]; grind, ha, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | succ t ih => exact ih.stp

/-! ### From bounded states merging is reached (uses Theorem 7) -/
/-- the same thing in division time, for two starting points z+a, z+b -/
def FuV (N : Nat) (a b z : G) : Prop := Vn N (z+a) = Vn N (z+b) ∧ od N (z+a) = od N (z+b)
/-- z and z+d coincide after n steps of T, with the same number of divisions -/
def FuT (n : Nat) (d z : G) : Prop := Tn n z = Tn n (z+d) ∧ dv n z = dv n (z+d)
theorem FuV.merged {N : Nat} {d z : G} (h : FuV N 0 d z) : FuT (N + od N z) d z := by
  obtain ⟨h1, h2⟩ := h
  rw [show z + 0 = z by grind] at h1 h2
  have a := Vn_Tn N z; have b := Vn_Tn N (z+d)
  exact ⟨by rw [← a.1, h1, b.1, h2], by rw [a.2, h2, b.2]⟩
theorem natR (x : Rat) : ∃ n : Nat, x ≤ (n:Rat) := Tree.arch x

theorem free_ordered (M : Nat) : ∃ K : Nat, ∀ (a b : G) (P Q : Rat) (t : Nat) (z : G), 0 ≤ P → 0 ≤ Q → LeW 1 a P → LeW 1 b Q →
    (orb a P z t).r = 0 → (orb b Q z t).r = 0 → (orb a P z t).m ≤ (orb b Q z t).m →
    lv (orb a P z t).m (orb b Q z t).m ≤ M → (orb a P z t).P ≤ (M:Rat) → (orb b Q z t).P ≤ (M:Rat) →
    ∃ K', K' ≤ K ∧ ∃ x : G, ∃ N, ∀ s : G, FuV N a b (z + p^t*(x + p^K'*s)) := by
  let C : Nat := (M + 3^M*M)*(M + 3^M*M)
  let B : Nat := C + 9^M
  refine ⟨162 + 10*B + (M+3)*(B+21), ?_⟩
  intro a b P Q t z hP hQ ha hb h h' hm hn hPM hQM
  obtain ⟨n, hn'⟩ : ∃ n, (orb b Q z t).m = (orb a P z t).m + n := ⟨(orb b Q z t).m - (orb a P z t).m, by omega⟩
  have hnM : n ≤ M := by unfold lv at hn; omega
  have g1 := orb_Gr a P hP ha z t; have g2 := orb_Gr b Q hQ hb z t
  obtain ⟨t1, m1, P1, A1, p0, p1, p2, p3⟩ := g1
  obtain ⟨t2, m2, P2, A2, q0, q1, q2, q3⟩ := g2
  obtain ⟨_, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    rcases p3 with h1 | h1 | h1
    · exact h1
    · omega
    · omega
  obtain ⟨_, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    rcases q3 with h1 | h1 | h1
    · exact h1
    · omega
    · omega
  generalize hx : (orb a P z t).v = x at *; generalize hy : (orb b Q z t).v = y at *
  -- size of the gap
  have h3n : (3:G)^n = R (3^n) := R3 n
  have hc : nn (y - 3^n*x) ≤ 2^B := by
    have e : p^t*(y - 3^n*x) = A2 + (-(3^n))*A1 := by
      have : p^t*(y - 3^n*x) = p^t*y - 3^n*(p^t*x) := by grind
      rw [this, p1, q1, hn']; grind
    have hw := w2_pos t
    have b1 : LeW (w2 t) ((-(3^n))*A1) (((3^M:Nat):Rat)*(orb a P z t).P) := by
      unfold LeW at *; rw [nsqR_mul]
      have : nsq (-((3:G)^n)) = ((3^n*3^n : Nat):Int) := by rw [h3n]; simp [nsq, R, Int.neg_mul_neg]
      rw [this]
      have l1 : 3^n ≤ 3^M := Nat.pow_le_pow_right (by omega) hnM
      have l2 : 3^n*3^n ≤ 3^M*3^M := Nat.mul_le_mul l1 l1
      have l3 : (((3^n*3^n:Nat):Int):Rat) ≤ ((3^M:Nat):Rat)*((3^M:Nat):Rat) := by
        rw [← Rat.natCast_mul]; exact_mod_cast l2
      have l4 : (0:Rat) ≤ (((3^n*3^n:Nat):Int):Rat) := by exact_mod_cast Nat.zero_le _
      have k1 := Rat.mul_le_mul_of_nonneg_left p2 l4
      have k2 := Rat.mul_le_mul_of_nonneg_right l3 (show 0 ≤ w2 t*((orb a P z t).P*(orb a P z t).P) from Rat.mul_nonneg (Rat.le_of_lt hw) (sq_nn _))
      grind
    have s0 : (0:Rat) ≤ ((3^M:Nat):Rat) := by exact_mod_cast Nat.zero_le _
    have b2 := LeW.add (Rat.le_of_lt hw) q0 (Rat.mul_nonneg s0 p0) q2 b1
    rw [← e] at b2
    unfold LeW at b2; rw [nsqR_mul, nsq_pn] at b2
    have b3 := Rat.le_of_mul_le_mul_left b2 hw
    have b4 : (orb b Q z t).P + ((3^M:Nat):Rat)*(orb a P z t).P ≤ ((M + 3^M*M : Nat):Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left hPM s0
      rw [Rat.natCast_add, Rat.natCast_mul]; grind
    have b5 : 0 ≤ (orb b Q z t).P + ((3^M:Nat):Rat)*(orb a P z t).P := by
      have := Rat.mul_nonneg s0 p0; grind
    have b6 : ((nsq (y - 3^n*x):Int):Rat) ≤ ((C:Nat):Rat) := by
      show _ ≤ (((M + 3^M*M)*(M + 3^M*M) : Nat):Rat)
      rw [Rat.natCast_mul]
      have k1 := Rat.mul_le_mul_of_nonneg_left b4 b5
      have k2 := Rat.mul_le_mul_of_nonneg_right b4 (show (0:Rat) ≤ ((M + 3^M*M : Nat):Rat) by grind)
      grind
    rw [← nn_cast] at b6
    have b7 : nn (y - 3^n*x) ≤ C := by exact_mod_cast b6
    have : B < 2^B := Nat.lt_two_pow_self
    have : C ≤ B := Nat.le_add_right _ _
    omega
  have hk : 9^n ≤ 2^B := by
    have l1 : 9^n ≤ 9^M := Nat.pow_le_pow_right (by omega) hnM
    have : B < 2^B := Nat.lt_two_pow_self
    have : 9^M ≤ B := Nat.le_add_left _ _
    omega
  obtain ⟨K, r', _, _, hK, _, N, hN⟩ := theorem7b n B (y - 3^n*x) hk hc 0 (by omega) 0
  refine ⟨K, Nat.le_trans hK (by have := Nat.mul_le_mul_right (B+21) (show n+3 ≤ M+3 by omega); omega), ?_⟩
  obtain ⟨i, s0, hi⟩ := inv3q (orb a P z t).m K
  refine ⟨i*(r' - x), t+N, fun s => ?_⟩
  have f1 := orb_free h (i*(r' - x) + p^K*s); have f2 := orb_free h' (i*(r' - x) + p^K*s)
  rw [hx] at f1; rw [hy] at f2
  have true_value : ∀ (a : G) (P : Rat) (ζ : G) (v : G) (m : Nat) (P' : Rat), orb a P ζ t = ⟨v,0,m,P'⟩ → Vn t (ζ+a) = v ∧ od t (ζ+a) = m := by
    intro a P ζ v m P' ho
    obtain ⟨t', m', h1, h2, h3⟩ := orb_V a P ζ t
    rw [ho] at h1 h3
    rcases h3 with ⟨_, rfl, rfl⟩ | h3 | h3
    · exact ⟨h1, h2⟩
    · simp at h3
    · simp at h3
  have v1 := true_value _ _ _ _ _ _ f1; have v2 := true_value _ _ _ _ _ _ f2
  have e1 : x + 3^(orb a P z t).m*(i*(r' - x) + p^K*s) = r' + p^K*(s0*(r'-x) + 3^(orb a P z t).m*s) := by
    have : x + 3^(orb a P z t).m*(i*(r' - x) + p^K*s) = x + (3^(orb a P z t).m*i)*(r'-x) + p^K*(3^(orb a P z t).m*s) := by grind
    rw [this, hi]; grind
  have e2 : y + 3^(orb b Q z t).m*(i*(r' - x) + p^K*s) =
      3^n*(x + 3^(orb a P z t).m*(i*(r' - x) + p^K*s)) + (y - 3^n*x) := by rw [hn']; grind
  rw [e2, e1] at v2; rw [e1] at v1
  obtain ⟨n1, n2⟩ := hN (s0*(r'-x) + 3^(orb a P z t).m*s)
  refine ⟨?_, ?_⟩
  · rw [Vn_add, Vn_add, v1.1, v2.1, n1]
  · rw [od_add, od_add, v1.1, v2.1, v1.2, v2.2, n2, hn']; omega

/-- nodes of the digit tree: t digits read, z their sum -/
def f0 (s : Nat × G) : Nat × G := (s.1+1, s.2)
def f1 (s : Nat × G) : Nat × G := (s.1+1, s.2 + p^s.1)
/-- the whole class z mod π^t merges -/
def Fu (d : G) (s : Nat × G) : Prop := ∃ N, ∀ x, FuV N 0 d (s.2 + p^s.1*x)
theorem Fu_ass (d : G) (s : Nat × G) (h : Fu d s) : Fu d (f0 s) ∧ Fu d (f1 s) := by
  obtain ⟨N, h⟩ := h
  constructor <;> refine ⟨N, fun x => ?_⟩
  · have := h (p*x); simp only [f0]; rwa [show s.2 + p^s.1*(p*x) = s.2 + p^(s.1+1)*x by grind] at this
  · have := h (1+p*x); simp only [f1]; rwa [show s.2 + p^s.1*(1+p*x) = s.2 + p^s.1 + p^(s.1+1)*x by grind] at this
theorem arrives (d : G) (K : Nat) (t : Nat) (z x : G) (h : ∃ N, ∀ s, FuV N 0 d (z + p^t*(x + p^K*s))) :
    Tree.Arr f0 f1 (Fu d) K (t, z) := by
  obtain ⟨N, h⟩ := h
  induction K generalizing t z x with
  | zero => refine ⟨N, fun s => ?_⟩; have := h (s - x); rwa [show z + p^t*(x + p^0*(s-x)) = z + p^t*s by grind] at this
  | succ K ih =>
    by_cases hx : Even x
    · obtain ⟨y, rfl⟩ := (even_iff x).1 hx
      left; apply ih (t+1) z y; intro s; have := h s
      rwa [show z + p^t*(p*y + p^(K+1)*s) = z + p^(t+1)*(y + p^K*s) by grind] at this
    · have : Even (x - 1) := by unfold Even at *; simp; omega
      obtain ⟨y, hy⟩ := (even_iff _).1 this
      right; apply ih (t+1) (z + p^t) y; intro s; have := h s
      rwa [show z + p^t*(x + p^(K+1)*s) = z + p^t + p^(t+1)*(y + p^K*s) by
        rw [show x = p*y + 1 by rw [← hy]; grind]; grind] at this

/-- W for the pair z, z+d -/
noncomputable def Wd (d : G) (s : Nat × G) : Rat := W 0 0 d (nn d : Rat) s.1 s.2
theorem Q0 (d : G) : (0:Rat) ≤ (nn d : Rat) := by exact_mod_cast Nat.zero_le _
theorem Qd (d : G) : LeW 1 d (nn d : Rat) := by
  unfold LeW; rw [← nn_cast]
  have : nn d ≤ nn d * nn d := by
    rcases Nat.eq_zero_or_pos (nn d) with h | h
    · rw [h]; omega
    · exact Nat.le_mul_of_pos_left _ h
  have h2 : ((nn d:Nat):Rat) ≤ ((nn d * nn d:Nat):Rat) := by exact_mod_cast this
  rw [Rat.natCast_mul] at h2
  have : (((nn d:Nat):Int):Rat) = ((nn d:Nat):Rat) := rfl
  rw [this]; grind
theorem P00 : LeW 1 0 0 := by unfold LeW; rw [show nsq 0 = 0 by decide]; grind
theorem W0_pos (o o' : Orb) (h : 0 ≤ o.P) (h' : 0 ≤ o'.P) : 0 ≤ W0 o o' := by
  have h1 := W0_nn o o' h h'
  have h2 := Fz.R_pos (lv o.m o'.m)
  have : ∀ r, 0 ≤ wt r := by intro r; unfold wt; (repeat' split) <;> grind
  have h3 := Rat.mul_nonneg (this o.r) h; have h4 := Rat.mul_nonneg (this o'.r) h'
  have := Rat.mul_nonneg (show 0 ≤ wt o.r*o.P + wt o'.r*o'.P by grind) (Rat.le_of_lt h2.1)
  grind
theorem Wd_nn (d : G) (s : Nat × G) : 0 ≤ Wd d s := by
  have := fun z t => W0_pos (orb 0 0 z t) (orb d (nn d) z t) (orb_P _ _ (by grind) _ _) (orb_P _ _ (Q0 d) _ _)
  unfold Wd W
  split
  · have a := this s.2 (s.1+1); have b := this (s.2+p^s.1) (s.1+1); grind
  · split
    · have a := this s.2 (s.1+2); have b := this (s.2+p^(s.1+1)) (s.1+2)
      have c := this (s.2+p^s.1) (s.1+2); have e := this (s.2+p^s.1+p^(s.1+1)) (s.1+2); grind
    · exact this _ _
def B0 (d : G) (s : Nat × G) : Prop := Good 0 0 d (nn d : Rat) s.1 s.2
theorem Wd_sup (d : G) (s : Nat × G) (h : ¬ B0 d s) : Wd d (f0 s) + Wd d (f1 s) ≤ 2*Wd d s :=
  W_sup (by grind) (Q0 d) h

/-- free states with W ≤ L -/
theorem rag0 (d : G) (L : Rat) : ∃ K, ∀ s : Nat × G, (orb 0 0 s.2 s.1).r = 0 → (orb d (nn d) s.2 s.1).r = 0 →
    Wd d s ≤ L → Tree.Arr f0 f1 (Fu d) K s := by
  obtain ⟨M0, hM0⟩ := natR L
  -- (P+Q) R(n) ≤ L with n ≤ M0
  have Rm : ∀ n m, n ≤ m → Fz.R m ≤ Fz.R n := by
    intro n m h; induction h with
    | refl => exact Rat.le_refl
    | step _ ih => simp only [Fz.R]; have := Fz.R_pos ‹Nat›; grind
  have hR := Fz.R_pos M0
  obtain ⟨M1, hM1⟩ := natR (L/Fz.R M0)
  obtain ⟨K, hK⟩ := free_ordered (M0+M1)
  refine ⟨K, fun s h h' hW => ?_⟩
  obtain ⟨t, z⟩ := s
  simp only at h h'
  unfold Wd at hW; simp only at hW
  rw [W_free (.inl h), mk_eta h, mk_eta h', W0_free] at hW
  have p1 := orb_P 0 0 (by grind) z t; have p2 := orb_P d _ (Q0 d) z t
  have c := clk_nn ⟨(orb 0 0 z t).v,0,(orb 0 0 z t).m,(orb 0 0 z t).P⟩ ⟨(orb d (nn d) z t).v,0,(orb d (nn d) z t).m,(orb d (nn d) z t).P⟩
  have g := Fz.gg_ge (lv (orb 0 0 z t).m (orb d (nn d) z t).m)
  have g' := Fz.gg_nn (lv (orb 0 0 z t).m (orb d (nn d) z t).m)
  have r := Fz.R_pos (lv (orb 0 0 z t).m (orb d (nn d) z t).m)
  have q := Rat.mul_nonneg (show 0 ≤ (orb 0 0 z t).P + (orb d (nn d) z t).P by grind) (Rat.le_of_lt r.1)
  have n1 : lv (orb 0 0 z t).m (orb d (nn d) z t).m ≤ M0 := by
    have : ((lv (orb 0 0 z t).m (orb d (nn d) z t).m : Nat):Rat) ≤ ((M0:Nat):Rat) := by grind
    exact_mod_cast this
  have q2 : (orb 0 0 z t).P + (orb d (nn d) z t).P ≤ ((M0+M1:Nat):Rat) := by
    have k1 := Rat.mul_le_mul_of_nonneg_left (Rm _ _ n1) (show 0 ≤ (orb 0 0 z t).P + (orb d (nn d) z t).P by grind)
    have k2 : ((orb 0 0 z t).P + (orb d (nn d) z t).P)*Fz.R M0 ≤ (L/Fz.R M0)*Fz.R M0 := by
      rw [Rat.div_mul_cancel (by grind)]; grind
    have k3 := Rat.le_of_mul_le_mul_right k2 hR.1
    have : (0:Rat) ≤ (M0:Rat) := by exact_mod_cast Nat.zero_le _
    rw [Rat.natCast_add]; grind
  have fin : ∃ K', K' ≤ K ∧ ∃ x : G, ∃ N, ∀ s : G, FuV N 0 d (z + p^t*(x + p^K'*s)) := by
    by_cases hm : (orb 0 0 z t).m ≤ (orb d (nn d) z t).m
    · exact hK 0 d 0 _ t z (by grind) (Q0 d) P00 (Qd d) h h' hm (by omega) (by grind) (by grind)
    · obtain ⟨K', h1, x, N, h2⟩ := hK d 0 _ 0 t z (Q0 d) (by grind) (Qd d) P00 h' h (by omega) (by rw [lv_sym]; omega) (by grind) (by grind)
      exact ⟨K', h1, x, N, fun s => ⟨(h2 s).1.symm, (h2 s).2.symm⟩⟩
  obtain ⟨K', h1, x, N, h2⟩ := fin
  exact Tree.Arr_mono (Fu_ass d) h1 _ (arrives d K' t z x ⟨N, h2⟩)

theorem Wd_f (d : G) (s : Nat × G) (L : Rat) (h : ¬ B0 d s) (hW : Wd d s ≤ L) : Wd d (f0 s) ≤ 2*L ∧ Wd d (f1 s) ≤ 2*L := by
  have := Wd_sup d s h; have := Wd_nn d (f0 s); have := Wd_nn d (f1 s); grind

theorem rag (d : G) (L : Rat) : ∃ K, ∀ s : Nat × G, Wd d s ≤ L → Tree.Arr f0 f1 (Fu d) K s := by
  obtain ⟨K0, h0⟩ := rag0 d L
  obtain ⟨K1, h1⟩ := rag0 d (2*L)
  obtain ⟨K2, h2⟩ := rag0 d (2*(2*L))
  have mono := fun {n m : Nat} (h : n ≤ m) s => Tree.Arr_mono (Fu_ass d) h s
  -- first group: at most one pending division
  have A : ∀ L' K', (∀ s : Nat × G, (orb 0 0 s.2 s.1).r = 0 → (orb d (nn d) s.2 s.1).r = 0 → Wd d s ≤ 2*L' → Tree.Arr f0 f1 (Fu d) K' s) →
      ∀ s : Nat × G, (orb 0 0 s.2 s.1).r ≤ 1 → (orb d (nn d) s.2 s.1).r ≤ 1 →
        ((orb 0 0 s.2 s.1).r = 1 ∨ (orb d (nn d) s.2 s.1).r = 1) → Wd d s ≤ L' → Tree.Arr f0 f1 (Fu d) (K'+1) s := by
    intro L' K' H s r1 r2 r3 hW
    obtain ⟨w1, w2⟩ := Wd_f d s L' (by unfold B0 Good; omega) hW
    obtain ⟨t, z⟩ := s
    simp only at r1 r2 r3
    have e : z + p^t = z + p^t*1 := by grind
    by_cases c1 : (orb 0 0 z t).r = 0
    · have c2 : (orb d (nn d) z t).r = 1 := by omega
      have f := orb_free c1 1; rw [← e] at f
      have g := orb_rmP d (nn d) z t 1; rw [← e] at g
      by_cases hv : Even (orb 0 0 z t).v
      · left; exact H _ (by simp [f0, orb, stp, c1, hv]) (by simp [f0, orb, stp, c2]) w1
      · right; exact H _ (by simp only [f1, orb, f, stp, (flip _).2 hv]; simp) (by simp [f1, orb, stp, g.1, c2]) w2
    · have c1' : (orb 0 0 z t).r = 1 := by omega
      by_cases c2 : (orb d (nn d) z t).r = 0
      · have f := orb_free c2 1; rw [← e] at f
        have g := orb_rmP 0 0 z t 1; rw [← e] at g
        by_cases hv : Even (orb d (nn d) z t).v
        · left; exact H _ (by simp [f0, orb, stp, c1']) (by simp [f0, orb, stp, c2, hv]) w1
        · right; exact H _ (by simp [f1, orb, stp, g.1, c1']) (by simp only [f1, orb, f, stp, (flip _).2 hv]; simp) w2
      · have c2' : (orb d (nn d) z t).r = 1 := by omega
        left; exact H _ (by simp [f0, orb, stp, c1']) (by simp [f0, orb, stp, c2']) w1
  refine ⟨K0+K1+K2+2, fun s hW => ?_⟩
  have r1 := orb_r2 0 0 s.2 s.1; have r2 := orb_r2 d (nn d) s.2 s.1
  by_cases c : (orb 0 0 s.2 s.1).r ≤ 1 ∧ (orb d (nn d) s.2 s.1).r ≤ 1
  · by_cases c' : (orb 0 0 s.2 s.1).r = 0 ∧ (orb d (nn d) s.2 s.1).r = 0
    · exact mono (by omega) s (h0 s c'.1 c'.2 hW)
    · exact mono (by omega) s (A L K1 h1 s c.1 c.2 (by omega) hW)
  · obtain ⟨w1, w2⟩ := Wd_f d s L (by unfold B0 Good; omega) hW
    obtain ⟨t, z⟩ := s
    simp only at r1 r2 c
    have e : z + p^t = z + p^t*1 := by grind
    -- after a suitable step we are left with at most one pending division
    have key : ∀ (a : G) (P : Rat), (orb a P z t).r ≠ 0 → (orb a P z (t+1)).r = (orb a P z t).r - 1 ∧ 
        (orb a P (z+p^t) (t+1)).r = (orb a P z t).r - 1 := by
      intro a P h
      have g := orb_rmP a P z t 1; rw [← e] at g
      have := orb_r2 a P z t
      have : (orb a P z t).r = 1 ∨ (orb a P z t).r = 2 := by omega
      rcases this with h | h <;> simp [orb, stp, g.1, h]
    have key0 : ∀ (a : G) (P : Rat), (orb a P z t).r = 0 → (orb a P z (t+1)).r = 0 ∨ (orb a P (z+p^t) (t+1)).r = 0 := by
      intro a P h
      have f := orb_free h 1; rw [← e] at f
      by_cases hv : Even (orb a P z t).v
      · left; simp [orb, stp, h, hv]
      · right; simp only [orb, f, stp, (flip _).2 hv]; simp
    have fin : ∀ s : Nat × G, (orb 0 0 s.2 s.1).r ≤ 1 → (orb d (nn d) s.2 s.1).r ≤ 1 →
        ((orb 0 0 s.2 s.1).r = 1 ∨ (orb d (nn d) s.2 s.1).r = 1) → Wd d s ≤ 2*L → Tree.Arr f0 f1 (Fu d) (K0+K1+K2+1) s :=
      fun s a b c hW => mono (by omega) s (A (2*L) K2 h2 s a b c hW)
    by_cases c1 : (orb 0 0 z t).r = 0
    · have k := key d (nn d) (by omega)
      rcases key0 0 0 c1 with h | h
      · left; exact fin _ (by simp only [f0]; omega) (by simp only [f0]; omega) (by simp only [f0]; omega) w1
      · right; exact fin _ (by simp only [f1]; omega) (by simp only [f1]; omega) (by simp only [f1]; omega) w2
    · have k := key 0 0 c1
      by_cases c2 : (orb d (nn d) z t).r = 0
      · rcases key0 d (nn d) c2 with h | h
        · left; exact fin _ (by simp only [f0]; omega) (by simp only [f0]; omega) (by simp only [f0]; omega) w1
        · right; exact fin _ (by simp only [f1]; omega) (by simp only [f1]; omega) (by simp only [f1]; omega) w2
      · have k' := key d (nn d) c2
        left; exact fin _ (by simp only [f0]; omega) (by simp only [f0]; omega) (by simp only [f0]; omega) w1

theorem good_W (d : G) (s : Nat × G) (h : B0 d s) : Wd d s ≤ Fz.us + Fz.gg 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Wd; rw [W_free (.inl h1), mk_eta h1, mk_eta h2, W0_free, h3, clk_0]
  have : lv (orb d (nn d) s.2 s.1).m (orb d (nn d) s.2 s.1).m = 0 := by unfold lv; omega
  rw [this]; simp only [Fz.R]; grind

theorem proportion (d : G) (e : Rat) (he : 0 < e) : ∃ N, ∀ n, N ≤ n → Tree.q f0 f1 (Fu d) n (0, 0) ≤ e :=
  Tree.merging_certain (Fu_ass d) (Wd d) (Wd_nn d) (Go := B0 d) (fun s _ h => Wd_sup d s h) (rag d) _ (good_W d) _ e he

/-! from merging in division time to merging with the same number of steps on the whole class -/
theorem od_m (P : Rat) (z : G) (t : Nat) : od t (z+0) = (orb 0 P z t).m := by
  obtain ⟨t', m', h1, h2, h3⟩ := orb_V 0 P z t
  have o1 : ∀ v : G, ¬ Even v → od 1 v = 1 ∧ od 2 v = 1 := by
    intro v h
    obtain ⟨s, hs⟩ := odd_form v h
    have hV := V_odd s (u_isU v); rw [← hs] at hV
    have : Even (V v) := by rw [hV]; exact (even_iff _).2 ⟨p*(3*s - p*u v), by grind⟩
    simp [od, h, this]
  rcases h3 with ⟨_, rfl, h⟩ | ⟨_, rfl, h, k⟩ | ⟨_, rfl, h, k⟩
  · rw [h2, h]
  · rw [od_add, h1, (o1 _ k).2, h2, h]
  · rw [od_add, h1, (o1 _ k).1, h2, h]
theorem od_loc (N T : Nat) (h : N ≤ T) (z x : G) : od N (z + p^T*x) = od N z := by
  obtain ⟨j, rfl⟩ : ∃ j, T = N+j := ⟨T-N, by omega⟩
  have a := od_m 0 (z + p^N*(p^j*x)) N; have b := od_m 0 z N
  rw [(orb_rmP 0 0 z N _).2.1, ← b] at a
  rw [show z + p^(N+j)*x = z + p^N*(p^j*x) + 0 by grind, a]; congr 1; grind
/-- the whole class merges, after the same number n of steps -/
def FuU (d : G) (s : Nat × G) : Prop := ∃ n, ∀ x, FuT n d (s.2 + p^s.1*x)
theorem FuU_ass (d : G) (s : Nat × G) (h : FuU d s) : FuU d (f0 s) ∧ FuU d (f1 s) := by
  obtain ⟨N, h⟩ := h
  constructor <;> refine ⟨N, fun x => ?_⟩
  · have := h (p*x); simp only [f0]; rwa [show s.2 + p^s.1*(p*x) = s.2 + p^(s.1+1)*x by grind] at this
  · have := h (1+p*x); simp only [f1]; rwa [show s.2 + p^s.1*(1+p*x) = s.2 + p^s.1 + p^(s.1+1)*x by grind] at this
theorem q_zero (d : G) (N : Nat) (m : Nat) (s : Nat × G) (hm : N ≤ s.1 + m) (h : ∀ x, FuV N 0 d (s.2 + p^s.1*x)) :
    Tree.q f0 f1 (FuU d) m s = 0 := by
  induction m generalizing s with
  | zero =>
    have : FuU d s := ⟨N + od N s.2, fun x => by
      have := (h x).merged; rwa [od_loc N s.1 (by omega)] at this⟩
    simp [Tree.q, this]
  | succ m ih =>
    have a := ih (f0 s) (by simp only [f0]; omega) (fun x => by
      have := h (p*x); simp only [f0]; rwa [show s.2 + p^s.1*(p*x) = s.2 + p^(s.1+1)*x by grind] at this)
    have b := ih (f1 s) (by simp only [f1]; omega) (fun x => by
      have := h (1+p*x); simp only [f1]; rwa [show s.2 + p^s.1*(1+p*x) = s.2 + p^s.1 + p^(s.1+1)*x by grind] at this)
    simp only [Tree.q, a, b]; grind
theorem q_unif (d : G) (n : Nat) (s : Nat × G) : ∃ N, ∀ m, N ≤ m → Tree.q f0 f1 (FuU d) m s ≤ Tree.q f0 f1 (Fu d) n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : Fu d s
    · obtain ⟨N, h'⟩ := h
      exact ⟨N, fun m hm => by rw [q_zero d N m s (by omega) h']; exact (Tree.q_le 0 s).1⟩
    · exact ⟨0, fun m _ => by have := (Tree.q_le (f := f0) (g := f1) (Fu := FuU d) m s).2; simp only [Tree.q, h, if_false]; exact this⟩
  | succ n ih =>
    obtain ⟨N1, h1⟩ := ih (f0 s); obtain ⟨N2, h2⟩ := ih (f1 s)
    refine ⟨N1+N2+1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    have := h1 m (by omega); have := h2 m (by omega)
    simp only [Tree.q]; grind
theorem proportionU (d : G) (e : Rat) (he : 0 < e) : ∃ N, ∀ n, N ≤ n → Tree.q f0 f1 (FuU d) n (0, 0) ≤ e := by
  obtain ⟨n, hn⟩ := proportion d e he
  obtain ⟨N, hN⟩ := q_unif d n (0,0)
  exact ⟨N, fun m hm => Rat.le_trans (hN m hm) (hn n (Nat.le_refl _))⟩

/-! ### Final statement: counting classes -/
/-- z with t known digits: all the ways of adding n digits 0/1 -/
def digitsFrom : Nat → Nat → G → List G
  | 0, _, z => [z]
  | n+1, t, z => digitsFrom n (t+1) z ++ digitsFrom n (t+1) (z + p^t)
/-- the 2^k sums b₀ + b₁π + … + b_{k-1}π^(k-1) with digits 0 or 1: one representative for each class mod π^k -/
def classes (k : Nat) : List G := digitsFrom k 0 0
theorem digits_len (n t : Nat) (z : G) : (digitsFrom n t z).length = 2^n := by
  induction n generalizing t z with
  | zero => rfl
  | succ n ih => simp [digitsFrom, ih]; omega
theorem digits_below (n t : Nat) (z r : G) (h : r ∈ digitsFrom n t z) : ∃ s, r = z + p^t*s := by
  induction n generalizing t z with
  | zero => simp [digitsFrom] at h; exact ⟨0, by rw [h]; grind⟩
  | succ n ih =>
    simp only [digitsFrom, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨s, hs⟩ := ih _ _ h; exact ⟨p*s, by rw [hs]; grind⟩
    · obtain ⟨s, hs⟩ := ih _ _ h; exact ⟨1+p*s, by rw [hs]; grind⟩
theorem digits_all (n t : Nat) (z x : G) : ∃ r ∈ digitsFrom n t z, ∃ s, z + p^t*x = r + p^(t+n)*s := by
  induction n generalizing t z x with
  | zero => exact ⟨z, by simp [digitsFrom], x, rfl⟩
  | succ n ih =>
    by_cases hx : Even x
    · obtain ⟨y, rfl⟩ := (even_iff x).1 hx
      obtain ⟨r, h1, s, h2⟩ := ih (t+1) z y
      exact ⟨r, by simp [digitsFrom, h1], s, by rw [show t+(n+1) = t+1+n by omega, ← h2]; grind⟩
    · have : Even (x - 1) := by unfold Even at *; simp; omega
      obtain ⟨y, hy⟩ := (even_iff _).1 this
      obtain ⟨r, h1, s, h2⟩ := ih (t+1) (z+p^t) y
      exact ⟨r, by simp [digitsFrom, h1], s, by
        rw [show t+(n+1) = t+1+n by omega, ← h2, show x = p*y + 1 by rw [← hy]; grind]; grind⟩
theorem pn_cancel (n : Nat) {a b : G} (h : p^n*a = p^n*b) : a = b := by
  induction n with
  | zero => grind
  | succ n ih => apply ih; apply p_cancel; grind
theorem digits_distinct (n t : Nat) (z : G) :
    (digitsFrom n t z).Pairwise (fun r r' => ¬ ∃ s, r' = r + p^(t+n)*s) := by
  induction n generalizing t z with
  | zero => simp [digitsFrom]
  | succ n ih =>
    simp only [digitsFrom]; rw [List.pairwise_append, show t+(n+1) = t+1+n by omega]
    refine ⟨ih _ _, ih _ _, ?_⟩
    rintro r hr r' hr' ⟨s, hs⟩
    obtain ⟨a, ha⟩ := digits_below _ _ _ _ hr; obtain ⟨b, hb⟩ := digits_below _ _ _ _ hr'
    have h1 : p^t*(1 + p*b) = p^t*(p*(a + p^n*s)) := by
      have : z + p^t + p^(t+1)*b = z + p^(t+1)*a + p^(t+1+n)*s := by rw [← hb, hs, ha]
      grind
    have h2 := pn_cancel t h1
    have h3 := even_yes (a + p^n*s); rw [← h2] at h3
    exact isU_odd (e := 1) (t := b) (by decide) h3
/-- there are 2^k classes mod π^k, every z lies in one of them, and they are all different -/
theorem classes_ok (k : Nat) : (classes k).length = 2^k ∧ (∀ z, ∃ r ∈ classes k, ∃ s, z = r + p^k*s) ∧
    (classes k).Pairwise (fun r r' => ¬ ∃ s, r' = r + p^k*s) := by
  refine ⟨digits_len _ _ _, fun z => ?_, by have := digits_distinct k 0 0; rwa [Nat.zero_add] at this⟩
  obtain ⟨r, h, s, h2⟩ := digits_all k 0 0 z
  exact ⟨r, h, s, by rw [Nat.zero_add] at h2; rw [← h2]; grind⟩
/-- the class r mod π^k merges: there is an n such that, for every z in the class, z and z+d coincide after n
    steps of T and with the same number of divisions -/
def MergedClass (d : G) (k : Nat) (r : G) : Prop :=
  ∃ n, ∀ x, Tn n (r + p^k*x) = Tn n (r + p^k*x + d) ∧ dv n (r + p^k*x) = dv n (r + p^k*x + d)
/-- how many of the 2^k classes merge -/
noncomputable def merged (d : G) (k : Nat) : Nat := ((classes k).filter (fun r => decide (MergedClass d k r))).length

theorem q_count (d : G) (n t : Nat) (z : G) : Tree.q f0 f1 (FuU d) n (t, z) * w2 n =
    w2 n - (((digitsFrom n t z).filter (fun r => decide (MergedClass d (t+n) r))).length : Nat) := by
  induction n generalizing t z with
  | zero =>
    by_cases h : MergedClass d t z
    · have h' : FuU d (t, z) := h
      simp [Tree.q, digitsFrom, h, h', w2]; try grind
    · have h' : ¬ FuU d (t, z) := h
      simp [Tree.q, digitsFrom, h, h', w2]; try grind
  | succ n ih =>
    have a := ih (t+1) z; have b := ih (t+1) (z+p^t)
    simp only [Tree.q, digitsFrom, List.filter_append, List.length_append, w2, f0, f1]
    rw [show t+(n+1) = t+1+n by omega, Rat.natCast_add]
    grind

/-- **Theorem 10.** For every distance d the proportion of classes mod π^k that merge tends to 1:
    for every M ≥ 1, from some k on the unmerged classes are at most 1/M of the total. -/
theorem theorem10 (d : G) (M : Nat) (hM : 1 ≤ M) :
    ∃ k0, ∀ k, k0 ≤ k → M*(2^k - merged d k) ≤ 2^k := by
  have hM' : (0:Rat) < (M:Rat) := by exact_mod_cast hM
  obtain ⟨N, hN⟩ := proportionU d (1/(M:Rat)) (by rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 hM'))
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  have h2 := q_count d k 0 0
  rw [Nat.zero_add] at h2
  have hw := w2_pos k
  have hw2 := w2_cast k
  have hle : merged d k ≤ 2^k := by
    have := List.length_filter_le (fun r => decide (MergedClass d k r)) (classes k)
    rw [(classes_ok k).1] at this; exact this
  have h3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hw)
  have h4 : ((2^k - merged d k : Nat):Rat) = w2 k - ((merged d k:Nat):Rat) := by
    have : ((2^k - merged d k + merged d k : Nat):Rat) = ((2^k:Nat):Rat) := by rw [Nat.sub_add_cancel hle]
    rw [Rat.natCast_add] at this; rw [hw2]; grind
  have h5 : Tree.q f0 f1 (FuU d) k (0,0) * w2 k = w2 k - ((merged d k:Nat):Rat) := by
    rw [h2]; rfl
  have h6 : ((M*(2^k - merged d k) : Nat):Rat) ≤ ((2^k:Nat):Rat) := by
    rw [Rat.natCast_mul, h4, ← hw2, ← h5]
    have := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hM')
    have e : (M:Rat)*(1/(M:Rat)*w2 k) = w2 k := by grind
    grind
  exact_mod_cast h6
end G
#print axioms G.theorem10
#print axioms G.classes_ok

namespace G
open Classical
/-! ### The proportion as in the paper: merging decided with at most k digits (Theorem 4) -/
/-- digits needed by the first n steps of T: the maximum of (divisions already made) + 1 if the step is a
    division, + 3 if it is a multiplication -/
def need : Nat → G → Nat
  | 0, _ => 0
  | n+1, z => if Even z then 1 + need n (T z) else max 3 (need n (T z))
theorem dv_le (n : Nat) (z : G) : dv n z ≤ n := by
  induction n generalizing z with
  | zero => simp [dv]
  | succ n ih => simp only [dv]; have := ih (T z); split <;> omega
theorem dv_need (n : Nat) (z : G) : dv n z ≤ need n z ∧ need n z ≤ dv n z + 3 := by
  induction n generalizing z with
  | zero => simp [dv, need]
  | succ n ih => simp only [dv, need]; have := ih (T z); split <;> omega
/-- **Locality lemma** (Theorem 4) -/
theorem locality (n k : Nat) (z x : G) (h : need n z ≤ k) :
    Tn n (z + p^k*x) = Tn n z + 3^(n - dv n z)*(p^(k - dv n z)*x) ∧ dv n (z + p^k*x) = dv n z ∧
      need n (z + p^k*x) = need n z := by
  induction n generalizing k z x with
  | zero => simp only [Tn, dv, need, Nat.sub_zero]; exact ⟨by grind, trivial, trivial⟩
  | succ n ih =>
    by_cases hz : Even z
    · simp only [need, hz, if_true] at h
      obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      have e : z + p^(j+1)*x = z + p*(p^j*x) := by grind
      have s := dim_shift hz (p^j*x)
      have t1 : T (z + p^(j+1)*x) = T z + p^j*x := by rw [e]; simp [T, hz, s.1, s.2]
      have t2 : Even (z + p^(j+1)*x) := by rw [e]; exact s.2
      obtain ⟨a, b, c⟩ := ih j (T z) x (by omega)
      simp only [Tn, dv, need, hz, t2, if_true, t1, a, b, c]
      rw [show n+1-(1+dv n (T z)) = n - dv n (T z) by omega, show j+1-(1+dv n (T z)) = j - dv n (T z) by omega]
      exact ⟨rfl, trivial, trivial⟩
    · simp only [need, hz, if_false] at h
      obtain ⟨j, rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
      have e : z + p^(j+3)*x = z + p^3*(p^j*x) := by grind
      have s := u_shift hz (p^j*x)
      have t2 : ¬ Even (z + p^(j+3)*x) := by rw [e]; exact s.2
      have t1 : T (z + p^(j+3)*x) = T z + p^(j+3)*(3*x) := by
        simp only [T, hz, t2, if_false]; rw [e, s.1]; grind
      obtain ⟨a, b, c⟩ := ih (j+3) (T z) (3*x) (by omega)
      have l := dv_le n (T z)
      simp only [Tn, dv, need, hz, t2, if_false, t1, a, b, c, Nat.zero_add]
      rw [show n+1-dv n (T z) = (n - dv n (T z))+1 by omega]
      exact ⟨by grind, trivial, trivial⟩
/-- z is in M_k(d): z and z+d coincide after n steps, with the same divisions, and k digits are enough to decide it -/
def Decided (d : G) (k : Nat) (z : G) : Prop :=
  ∃ n, Tn n z = Tn n (z+d) ∧ dv n z = dv n (z+d) ∧ need n z ≤ k ∧ need n (z+d) ≤ k
/-- M_k(d) is a union of classes mod π^k -/
theorem decided_class (d : G) (k : Nat) (z x : G) : Decided d k (z + p^k*x) ↔ Decided d k z := by
  have key : ∀ z x : G, Decided d k z → Decided d k (z + p^k*x) := by
    rintro z x ⟨n, h1, h2, h3, h4⟩
    obtain ⟨a, b, c⟩ := locality n k z x h3
    obtain ⟨a', b', c'⟩ := locality n k (z+d) x h4
    have e : z + p^k*x + d = z + d + p^k*x := by grind
    exact ⟨n, by rw [e, a, a', h1, h2], by rw [e, b, b', h2], by omega, by rw [e]; omega⟩
  refine ⟨fun h => ?_, key z x⟩
  have := key _ (-x) h
  rwa [show z + p^k*x + p^k*(-x) = z by grind] at this
/-- a decided class is also merged in the sense of theorem10 -/
theorem decided_merged (d : G) (k : Nat) (r : G) (h : Decided d k r) : MergedClass d k r := by
  obtain ⟨n, h1, h2, h3, h4⟩ := h
  refine ⟨n, fun x => ?_⟩
  obtain ⟨a, b, _⟩ := locality n k r x h3
  obtain ⟨a', b', _⟩ := locality n k (r+d) x h4
  have e : r + p^k*x + d = r + d + p^k*x := by grind
  exact ⟨by rw [e, a, a', h1, h2], by rw [e, b, b', h2]⟩
/-- numerator of f_k(d): how many of the 2^k classes lie in M_k(d) -/
noncomputable def decided (d : G) (k : Nat) : Nat := ((classes k).filter (fun r => decide (Decided d k r))).length

def FuD (d : G) (s : Nat × G) : Prop := Decided d s.1 s.2
theorem qD_zero (d : G) (N : Nat) (m : Nat) (s : Nat × G) (hm : N + 3 ≤ s.1 + m) (h : ∀ x, FuV N 0 d (s.2 + p^s.1*x)) :
    Tree.q f0 f1 (FuD d) m s = 0 := by
  induction m generalizing s with
  | zero =>
    have : FuD d s := by
      have h0 := h 0
      rw [show s.2 + p^s.1*0 = s.2 by grind] at h0
      have hf := h0.merged
      have e := (Vn_Tn N s.2).2
      have b1 := (dv_need (N + od N s.2) s.2).2
      have b2 := (dv_need (N + od N s.2) (s.2+d)).2
      have h2 := hf.2
      exact ⟨N + od N s.2, hf.1, hf.2, by omega, by omega⟩
    simp [Tree.q, this]
  | succ m ih =>
    have a := ih (f0 s) (by simp only [f0]; omega) (fun x => by
      have := h (p*x); simp only [f0]; rwa [show s.2 + p^s.1*(p*x) = s.2 + p^(s.1+1)*x by grind] at this)
    have b := ih (f1 s) (by simp only [f1]; omega) (fun x => by
      have := h (1+p*x); simp only [f1]; rwa [show s.2 + p^s.1*(1+p*x) = s.2 + p^s.1 + p^(s.1+1)*x by grind] at this)
    simp only [Tree.q, a, b]; grind
theorem qD_unif (d : G) (n : Nat) (s : Nat × G) : ∃ N, ∀ m, N ≤ m → Tree.q f0 f1 (FuD d) m s ≤ Tree.q f0 f1 (Fu d) n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : Fu d s
    · obtain ⟨N, h'⟩ := h
      exact ⟨N+3, fun m hm => by rw [qD_zero d N m s (by omega) h']; exact (Tree.q_le 0 s).1⟩
    · exact ⟨0, fun m _ => by have := (Tree.q_le (f := f0) (g := f1) (Fu := FuD d) m s).2; simp only [Tree.q, h, if_false]; exact this⟩
  | succ n ih =>
    obtain ⟨N1, h1⟩ := ih (f0 s); obtain ⟨N2, h2⟩ := ih (f1 s)
    refine ⟨N1+N2+1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    have := h1 m (by omega); have := h2 m (by omega)
    simp only [Tree.q]; grind
theorem qD_count (d : G) (n t : Nat) (z : G) : Tree.q f0 f1 (FuD d) n (t, z) * w2 n =
    w2 n - (((digitsFrom n t z).filter (fun r => decide (Decided d (t+n) r))).length : Nat) := by
  induction n generalizing t z with
  | zero =>
    by_cases h : Decided d t z
    · have h' : FuD d (t, z) := h
      simp [Tree.q, digitsFrom, h, h', w2]; try grind
    · have h' : ¬ FuD d (t, z) := h
      simp [Tree.q, digitsFrom, h, h', w2]; try grind
  | succ n ih =>
    have a := ih (t+1) z; have b := ih (t+1) (z+p^t)
    simp only [Tree.q, digitsFrom, List.filter_append, List.length_append, w2, f0, f1]
    rw [show t+(n+1) = t+1+n by omega, Rat.natCast_add]
    grind
theorem decided_le (d : G) (k : Nat) : decided d k ≤ 2^k := by
  have := List.length_filter_le (fun r => decide (Decided d k r)) (classes k)
  rw [(classes_ok k).1] at this; exact this

/-- **Theorem 10, with the definition used in the paper.** f_k(d) = decided d k / 2^k tends to 1:
    for every d and every M ≥ 1, from some k on 1 - f_k(d) ≤ 1/M. -/
theorem theorem10_paper (d : G) (M : Nat) (hM : 1 ≤ M) :
    ∃ k0, ∀ k, k0 ≤ k → decided d k ≤ 2^k ∧ M*(2^k - decided d k) ≤ 2^k := by
  have hM' : (0:Rat) < (M:Rat) := by exact_mod_cast hM
  obtain ⟨n, hn⟩ := proportion d (1/(M:Rat)) (by rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 hM'))
  obtain ⟨N, hN⟩ := qD_unif d n (0,0)
  refine ⟨N, fun k hk => ⟨decided_le d k, ?_⟩⟩
  have h1 := Rat.le_trans (hN k hk) (hn n (Nat.le_refl _))
  have h2 := qD_count d k 0 0
  rw [Nat.zero_add] at h2
  have hw := w2_pos k
  have hw2 := w2_cast k
  have hle := decided_le d k
  have h3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hw)
  have h4 : ((2^k - decided d k : Nat):Rat) = w2 k - ((decided d k:Nat):Rat) := by
    have : ((2^k - decided d k + decided d k : Nat):Rat) = ((2^k:Nat):Rat) := by rw [Nat.sub_add_cancel hle]
    rw [Rat.natCast_add] at this; rw [hw2]; grind
  have h5 : Tree.q f0 f1 (FuD d) k (0,0) * w2 k = w2 k - ((decided d k:Nat):Rat) := by rw [h2]; rfl
  have h6 : ((M*(2^k - decided d k) : Nat):Rat) ≤ ((2^k:Nat):Rat) := by
    rw [Rat.natCast_mul, h4, ← hw2, ← h5]
    have := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hM')
    have e : (M:Rat)*(1/(M:Rat)*w2 k) = w2 k := by grind
    grind
  exact_mod_cast h6
end G
#print axioms G.theorem10_paper
#print axioms G.decided_class
#print axioms G.decided_merged

namespace G
open Classical
/-! ### Lower bound: 1 - f_k(d) ≥ C(2m,m)/4^m, m = ⌊(k+2)/3⌋ -/
/-- proportion of the lazy walks (-1, 0, +1 with weights 1/4, 1/2, 1/4) that start from n and do not touch 0 in J jumps -/
def Sv : Nat → Nat → Rat
  | _, 0 => 0
  | 0, _+1 => 1
  | J+1, n+1 => 1/4*Sv J (n+2) + 1/2*Sv J (n+1) + 1/4*Sv J n
/-- the same starting from 0, without counting the start -/
def h0 : Nat → Rat
  | 0 => 1
  | J+1 => 1/2*Sv J 1
theorem Sv_bd (J n : Nat) : 0 ≤ Sv J n ∧ Sv J n ≤ 1 := by
  induction J generalizing n with
  | zero => cases n <;> simp only [Sv] <;> grind
  | succ J ih => 
    cases n with
    | zero => simp only [Sv]; grind
    | succ n => simp only [Sv]; have := ih n; have := ih (n+1); have := ih (n+2); grind
theorem Sv_0 (J : Nat) : Sv J 0 = 0 := by cases J <;> rfl
theorem Sv_anti1 (J n : Nat) : Sv (J+1) n ≤ Sv J n := by
  induction J generalizing n with
  | zero => 
    cases n with
    | zero => simp only [Sv]; grind
    | succ n => have := (Sv_bd 1 (n+1)).2; simp only [Sv] at *; exact this
  | succ J ih => 
    cases n with
    | zero => simp only [Sv]; grind
    | succ n => 
      have := ih n; have := ih (n+1); have := ih (n+2)
      rw [show Sv (J+1+1) (n+1) = 1/4*Sv (J+1) (n+2) + 1/2*Sv (J+1) (n+1) + 1/4*Sv (J+1) n from rfl,
        show Sv (J+1) (n+1) = 1/4*Sv J (n+2) + 1/2*Sv J (n+1) + 1/4*Sv J n from rfl] at *
      grind
theorem Sv_anti {J J' : Nat} (h : J ≤ J') (n : Nat) : Sv J' n ≤ Sv J n := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih => exact Rat.le_trans (Sv_anti1 _ n) ih
theorem h0_bd (J : Nat) : 0 ≤ h0 J ∧ h0 J ≤ 1 := by
  cases J with
  | zero => simp only [h0]; grind
  | succ J => simp only [h0]; have := Sv_bd J 1; grind
theorem h0_anti {J J' : Nat} (h : J ≤ J') : h0 J' ≤ h0 J := by
  cases J' with
  | zero => rw [show J = 0 by omega]; exact Rat.le_refl
  | succ J' =>
    cases J with
    | zero => exact (h0_bd _).2
    | succ J => simp only [h0]; have := Sv_anti (show J ≤ J' by omega) 1; grind
/-- active times possible with n digits -/
def m3 (n : Nat) : Nat := (n+2)/3
/-- value when the two points are in the same regime -/
noncomputable def Lp (J n : Nat) (v v' : G) : Rat := if n = 0 then (if v = v' then 0 else h0 J) else Sv J n
theorem Lp_bd (J n : Nat) (v v' : G) : 0 ≤ Lp J n v v' ∧ Lp J n v v' ≤ 1 := by
  unfold Lp; have := h0_bd J; have := Sv_bd J n; (repeat' split) <;> grind
theorem Lp_ge (J n : Nat) (v v' : G) : Sv J n ≤ Lp J n v v' := by
  unfold Lp; have := h0_bd J; split
  · rename_i h; subst h; rw [Sv_0]; split <;> grind
  · exact Rat.le_refl
theorem Lp_mono {J J' n : Nat} {v v' x x' : G} (h : J ≤ J') (hv : n = 0 → v ≠ v' → x ≠ x') : Lp J' n v v' ≤ Lp J n x x' := by
  unfold Lp
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn]
    by_cases e : v = v'
    · rw [if_pos e]; split
      · exact Rat.le_refl
      · exact (h0_bd J).1
    · rw [if_neg e, if_neg (hv hn e)]; exact h0_anti h
  · rw [if_neg hn, if_neg hn]; exact Sv_anti h n
noncomputable def Lo (n : Nat) (o o' : Orb) : Rat :=
  if o.r = o'.r then Lp (m3 (n - o.r)) (lv o.m o'.m) o.v o'.v
  else if o.r = 0 then
    (if o'.r = 1 then 3/4*Sv (m3 (n-1)) (lv o.m o'.m) + 1/4*Sv (m3 (n-1)) (lv (o.m+1) o'.m)
     else 1/2*Sv (m3 (n-2)) (lv o.m o'.m) + 1/2*Sv (m3 (n-2)) (lv (o.m+1) o'.m))
  else if o'.r = 0 then
    (if o.r = 1 then 3/4*Sv (m3 (n-1)) (lv o.m o'.m) + 1/4*Sv (m3 (n-1)) (lv o.m (o'.m+1))
     else 1/2*Sv (m3 (n-2)) (lv o.m o'.m) + 1/2*Sv (m3 (n-2)) (lv o.m (o'.m+1)))
  else if o.r = 1 then 3/4*Sv (m3 (n-2)) (lv o.m o'.m) + 1/4*Sv (m3 (n-2)) (lv (o.m+1) o'.m)
  else 3/4*Sv (m3 (n-2)) (lv o.m o'.m) + 1/4*Sv (m3 (n-2)) (lv o.m (o'.m+1))
theorem Lo_sym (n : Nat) (o o' : Orb) (h : o.r ≤ 2) (h' : o'.r ≤ 2) : Lo n o o' = Lo n o' o := by
  obtain ⟨v, r, m, P⟩ := o; obtain ⟨v', r', m', P'⟩ := o'
  have e : ∀ J k, Lp J k v v' = Lp J k v' v := by intro J k; unfold Lp; simp only [eq_comm]
  unfold Lo; simp only at *
  rw [lv_sym m m', lv_sym (m+1) m', lv_sym m (m'+1)]
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have : r' = 0 ∨ r' = 1 ∨ r' = 2 := by omega
  rcases ‹r = 0 ∨ r = 1 ∨ r = 2› with rfl | rfl | rfl <;> rcases ‹r' = 0 ∨ r' = 1 ∨ r' = 2› with rfl | rfl | rfl <;> simp [e]
theorem Lo_le1 (n : Nat) (o o' : Orb) : Lo n o o' ≤ 1 := by
  have a := fun J k => Sv_bd J k
  have b := fun J k => Lp_bd J k o.v o'.v
  unfold Lo; (repeat' split) <;> grind

theorem half3_inj {v v' : G} (h : ¬ Even v) (h' : ¬ Even v') (e : half3 v = half3 v') : v = v' := by
  have a := half3_spec h; have b := half3_spec h'
  rw [e, b] at a
  have c1 := congrArg G.re a; have c2 := congrArg G.im a
  have u1 := u_isU v; have u2 := u_isU v'
  have k : ∀ w, IsU w → (-1 ≤ w.re ∧ w.re ≤ 1) ∧ (-1 ≤ w.im ∧ w.im ≤ 1) := by
    intro w hw; rcases hw with h|h|h|h <;> subst h <;> decide
  have := k _ u1; have := k _ u2
  simp at c1 c2
  ext <;> omega
theorem dim_inj {v v' : G} (h : Even v) (h' : Even v') (e : halve v = halve v') : v = v' := by
  obtain ⟨a, rfl⟩ := (even_iff _).1 h; obtain ⟨b, rfl⟩ := (even_iff _).1 h'
  rw [dim_p, dim_p] at e; rw [e]

section
variable {a b : G} {P Q : Rat} {t : Nat} {z : G}
theorem Lo_step20 (n : Nat) (h : (orb a P z t).r = 2) (h' : (orb b Q z t).r = 0) :
    2*Lo (n+1) (orb a P z t) (orb b Q z t) ≤ Lo n (orb a P z (t+1)) (orb b Q z (t+1)) + Lo n (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h' 1; have g := orb_rmP a P z t 1
  rw [← e] at f g
  have w := mk_eta h'
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  have an := fun k => Sv_anti (show m3 (n-2) ≤ m3 (n-1) by unfold m3; omega) k
  have a1 := an (lv (orb a P z t).m (orb b Q z t).m); have a2 := an (lv (orb a P z t).m ((orb b Q z t).m+1))
  by_cases hv : Even (orb b Q z t).v
  · have nv : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl.1 k hv
    simp [Lo, orb, stp, h, h', f, g, hv, nv, lv_ss, show n+1-2 = n-1 by omega]; grind
  · have nv := fl.2 hv
    simp [Lo, orb, stp, h, h', f, g, hv, nv, lv_ss, show n+1-2 = n-1 by omega]; grind
theorem Lo_step10 (n : Nat) (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 0) :
    2*Lo (n+1) (orb a P z t) (orb b Q z t) ≤ Lo n (orb a P z (t+1)) (orb b Q z (t+1)) + Lo n (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h' 1; have g := orb_rmP a P z t 1
  rw [← e] at f g
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  have an := fun k => Sv_anti (show m3 (n-2) ≤ m3 n by unfold m3; omega) k
  have a1 := an (lv (orb a P z t).m (orb b Q z t).m); have a2 := an (lv (orb a P z t).m ((orb b Q z t).m+1))
  have lp := fun x y => Lp_ge (m3 n) (lv (orb a P z t).m (orb b Q z t).m) x y
  by_cases hv : Even (orb b Q z t).v
  · have nv : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl.1 k hv
    simp [Lo, orb, stp, h, h', f, g, hv, nv, lv_ss]
    have := lp (half3 (orb a P z t).v) (halve (orb b Q z t).v); grind
  · have nv := fl.2 hv
    simp [Lo, orb, stp, h, h', f, g, hv, nv, lv_ss]
    have := lp (half3 (orb a P (z+p^t) t).v) (halve ((orb b Q z t).v + 3^(orb b Q z t).m*1)); 
    try rw [show (3:G)^(orb b Q z t).m*1 = 3^(orb b Q z t).m by grind] at *
    grind
theorem Lo_step12 (n : Nat) (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 2) :
    2*Lo (n+1) (orb a P z t) (orb b Q z t) ≤ Lo n (orb a P z (t+1)) (orb b Q z (t+1)) + Lo n (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) := by
  have e : z + p^t = z + p^t*1 := by grind
  have g := orb_rmP a P z t 1; have g' := orb_rmP b Q z t 1
  rw [← e] at g g'
  simp [Lo, orb, stp, h, h', g, g', show n+1-2 = n-1 by omega]; grind
/-- both busy in the same way -/
theorem Lo_stepU (n : Nat) (h : (orb a P z t).r ≠ 0) (h' : (orb b Q z t).r = (orb a P z t).r) :
    2*Lo (n+1) (orb a P z t) (orb b Q z t) ≤ Lo n (orb a P z (t+1)) (orb b Q z (t+1)) + Lo n (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) := by
  have e : z + p^t = z + p^t*1 := by grind
  have s := orb_shift a P z t 1; have s' := orb_shift b Q z t 1
  rw [← e] at s s'
  have key : ∀ ζ, (orb a P ζ t).r = (orb a P z t).r → (orb b Q ζ t).r = (orb a P z t).r → (orb a P ζ t).m = (orb a P z t).m → (orb b Q ζ t).m = (orb b Q z t).m →
      (lv (orb a P z t).m (orb b Q z t).m = 0 → (orb a P z t).v ≠ (orb b Q z t).v → (orb a P ζ t).v ≠ (orb b Q ζ t).v) →
      Lo (n+1) (orb a P z t) (orb b Q z t) ≤ Lo n (orb a P ζ (t+1)) (orb b Q ζ (t+1)) := by
    intro ζ h1 h2 h3 h4 h5
    have o1 := orb_r a P ζ t; have o2 := orb_r b Q ζ t
    have r2 := orb_r2 a P z t
    have c : (orb a P z t).r = 1 ∨ (orb a P z t).r = 2 := by omega
    rcases c with c | c
    · have p1 : ¬ Even (orb a P ζ t).v := by
        rcases o1 with k | k | k
        · omega
        · exact k.2
        · exact k.2
      have p2 : ¬ Even (orb b Q ζ t).v := by
        rcases o2 with k | k | k
        · omega
        · exact k.2
        · exact k.2
      simp only [Lo, orb, stp, h1, h2, h3, h4, h', c, if_true]
      exact Lp_mono (by simp) (fun k1 k2 k3 => h5 k1 k2 (half3_inj p1 p2 k3))
    · simp only [Lo, orb, stp, h1, h2, h3, h4, h', c, if_true]
      exact Lp_mono (by simp) h5
  have k1 := key z rfl h' rfl rfl (fun _ h => h)
  have k2 := key (z+p^t) s.1 (by rw [s'.1, h']) s.2.1 s'.2.1 (by
    intro l hne heq
    apply hne
    have hm : (orb a P z t).m = (orb b Q z t).m := by unfold lv at l; omega
    rcases s.2.2.2 with ⟨c, _⟩ | ⟨c, _, m, hm1, c2⟩ | ⟨c, _, m, hm1, c2⟩
    · omega
    · rcases s'.2.2.2 with ⟨c', _⟩ | ⟨c', _, m', hm1', c2'⟩ | ⟨c', _⟩
      · omega
      · obtain rfl : m = m' := by omega
        rw [c2, c2'] at heq; grind
      · omega
    · rcases s'.2.2.2 with ⟨c', _⟩ | ⟨c', _⟩ | ⟨c', _, m', hm1', c2'⟩
      · omega
      · omega
      · obtain rfl : m = m' := by omega
        rw [c2, c2'] at heq; grind)
  grind
/-- both free -/
theorem Lo_step00 (n : Nat) (h : (orb a P z t).r = 0) (h' : (orb b Q z t).r = 0) :
    2*Lo (n+1) (orb a P z t) (orb b Q z t) ≤ Lo n (orb a P z (t+1)) (orb b Q z (t+1)) + Lo n (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h 1; have f' := orb_free h' 1
  rw [← e] at f f'
  have fl := flip (v := (orb a P z t).v) (orb a P z t).m
  have fl' := flip (v := (orb b Q z t).v) (orb b Q z t).m
  -- same parity
  have ug : ∀ ζ v v', orb a P ζ t = ⟨v, 0, (orb a P z t).m, (orb a P z t).P⟩ → orb b Q ζ t = ⟨v', 0, (orb b Q z t).m, (orb b Q z t).P⟩ →
      (lv (orb a P z t).m (orb b Q z t).m = 0 → (orb a P z t).v ≠ (orb b Q z t).v → v ≠ v') → (Even v ↔ Even v') →
      Lo (n+1) (orb a P z t) (orb b Q z t) ≤ Lo n (orb a P ζ (t+1)) (orb b Q ζ (t+1)) := by
    intro ζ v v' h1 h2 h3 h4
    by_cases hv : Even v
    · have hv' := h4.1 hv
      simp only [Lo, orb, stp, h1, h2, h, h', hv, hv', if_true]
      exact Lp_mono (by unfold m3; omega) (fun k1 k2 k3 => h3 k1 k2 (dim_inj hv hv' k3))
    · have hv' : ¬ Even v' := fun k => hv (h4.2 k)
      simp only [Lo, orb, stp, h1, h2, h, h', hv, hv', if_true, if_false, lv_ss]
      exact Lp_mono (by unfold m3; omega) h3
  -- different parities: the first odd, the second even
  have mi : ∀ ζ v v', orb a P ζ t = ⟨v, 0, (orb a P z t).m, (orb a P z t).P⟩ → orb b Q ζ t = ⟨v', 0, (orb b Q z t).m, (orb b Q z t).P⟩ →
      (¬ Even v → Even v' → Lo n (orb a P ζ (t+1)) (orb b Q ζ (t+1)) = 1/2*Sv (m3 (n-2)) (lv ((orb a P z t).m+1) (orb b Q z t).m)
        + 1/2*Sv (m3 (n-2)) (lv (orb a P z t).m (orb b Q z t).m)) ∧
      (Even v → ¬ Even v' → Lo n (orb a P ζ (t+1)) (orb b Q ζ (t+1)) = 1/2*Sv (m3 (n-2)) (lv (orb a P z t).m ((orb b Q z t).m+1))
        + 1/2*Sv (m3 (n-2)) (lv (orb a P z t).m (orb b Q z t).m)) := by
    intro ζ v v' h1 h2
    constructor <;> intro hv hv' <;> simp [Lo, orb, stp, h1, h2, hv, hv', lv_ss]
  have w := mk_eta h; have w' := mk_eta h'
  have att : (orb a P z t).v ≠ (orb b Q z t).v → 2*Lo (n+1) (orb a P z t) (orb b Q z t) ≤ 1/2*Sv (m3 (n-2)) (lv ((orb a P z t).m+1) (orb b Q z t).m)
        + 1/2*Sv (m3 (n-2)) (lv (orb a P z t).m (orb b Q z t).m) + (1/2*Sv (m3 (n-2)) (lv (orb a P z t).m ((orb b Q z t).m+1))
        + 1/2*Sv (m3 (n-2)) (lv (orb a P z t).m (orb b Q z t).m)) := by
    intro hne
    simp only [Lo, h, h', if_true, Nat.sub_zero, Lp, hne, if_false]
    rw [show m3 (n+1) = m3 (n-2) + 1 by unfold m3; omega]
    generalize (orb a P z t).m = m; generalize (orb b Q z t).m = m'
    generalize m3 (n-2) = J
    have c : lv m m' = 0 ∧ lv (m+1) m' = 1 ∧ lv m (m'+1) = 1 ∨ ∃ i, lv m m' = i+1 ∧ (lv (m+1) m' = i ∧ lv m (m'+1) = i+2 ∨ lv (m+1) m' = i+2 ∧ lv m (m'+1) = i) := by
      by_cases k : lv m m' = 0
      · left; unfold lv at *; omega
      · right; exact ⟨lv m m' - 1, by unfold lv at *; omega⟩
    rcases c with ⟨c1, c2, c3⟩ | ⟨i, c1, ⟨c2, c3⟩ | ⟨c2, c3⟩⟩
    · rw [c1, c2, c3, if_pos rfl]; simp only [h0, Sv_0]; grind
    · rw [c1, c2, c3, if_neg (by omega)]; simp only [Sv]; grind
    · rw [c1, c2, c3, if_neg (by omega)]; simp only [Sv]; grind
  have sh : lv (orb a P z t).m (orb b Q z t).m = 0 → (orb a P z t).v ≠ (orb b Q z t).v → (orb a P z t).v + 3^(orb a P z t).m*1 ≠ (orb b Q z t).v + 3^(orb b Q z t).m*1 := by
    intro l hne heq
    have hm : (orb a P z t).m = (orb b Q z t).m := by unfold lv at l; omega
    rw [hm] at heq; exact hne (by grind)
  by_cases hv : Even (orb a P z t).v <;> by_cases hv' : Even (orb b Q z t).v
  · have k1 := ug z _ _ w w' (fun _ h => h) (by simp [hv, hv'])
    have k2 := ug (z+p^t) _ _ f f' sh (by rw [fl, fl']; simp [hv, hv'])
    grind
  · rw [(mi z _ _ w w').2 hv hv', (mi (z+p^t) _ _ f f').1 (fun k => fl.1 k hv) (fl'.2 hv')]
    have := att (by intro k; rw [k] at hv; exact hv' hv); grind
  · rw [(mi z _ _ w w').1 hv hv', (mi (z+p^t) _ _ f f').2 (fl.2 hv) (fun k => fl'.1 k hv')]
    exact att (by intro k; rw [k] at hv; exact hv hv')
  · have k1 := ug z _ _ w w' (fun _ h => h) (by simp [hv, hv'])
    have k2 := ug (z+p^t) _ _ f f' sh (by rw [fl, fl']; simp [hv, hv'])
    grind
theorem Lo_step (n : Nat) :
    2*Lo (n+1) (orb a P z t) (orb b Q z t) ≤ Lo n (orb a P z (t+1)) (orb b Q z (t+1)) + Lo n (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) := by
  have r1 := orb_r2 a P z t; have r2 := orb_r2 b Q z t
  have sy := fun n z t => Lo_sym n (orb a P z t) (orb b Q z t) (orb_r2 ..) (orb_r2 ..)
  have c1 : (orb a P z t).r = 0 ∨ (orb a P z t).r = 1 ∨ (orb a P z t).r = 2 := by omega
  have c2 : (orb b Q z t).r = 0 ∨ (orb b Q z t).r = 1 ∨ (orb b Q z t).r = 2 := by omega
  rcases c1 with h | h | h <;> rcases c2 with h' | h' | h'
  · exact Lo_step00 n h h'
  · rw [sy, sy, sy]; exact Lo_step10 n h' h
  · rw [sy, sy, sy]; exact Lo_step20 n h' h
  · exact Lo_step10 n h h'
  · exact Lo_stepU n (by omega) (by omega)
  · exact Lo_step12 n h h'
  · exact Lo_step20 n h h'
  · rw [sy, sy, sy]; exact Lo_step12 n h' h
  · exact Lo_stepU n (by omega) (by omega)
end

/-! merging decided with t digits: at time t the two states are equal -/
def run : Nat → Orb → Orb
  | 0, o => o
  | t+1, o => run t (stp o)
theorem run_succ (t : Nat) (o : Orb) : run (t+1) o = stp (run t o) := by
  induction t generalizing o with
  | zero => rfl
  | succ t ih => rw [run, ih]; rfl
theorem orb_run (a : G) (P : Rat) (z : G) (t : Nat) : orb a P z t = run t ⟨z+a, 0, 0, P⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ← ih]; rfl
/-- same v, same r, multiplications that differ by c -/
def Sim (c : Nat) (o o' : Orb) : Prop := o.v = o'.v ∧ o.r = o'.r ∧ o.m = c + o'.m
theorem Sim.stp {c : Nat} {o o' : Orb} (h : Sim c o o') : Sim c (stp o) (stp o') := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold G.stp Sim; rw [h1, h2, h3]
  repeat' split
  all_goals simp; try omega
theorem Sim.run {c : Nat} {o o' : Orb} (h : Sim c o o') (t : Nat) : Sim c (run t o) (run t o') := by
  induction t generalizing o o' with
  | zero => exact h
  | succ t ih => exact ih h.stp
theorem Sim.trans {c c' : Nat} {o o' o'' : Orb} (h : Sim c o o') (h' : Sim c' o' o'') : Sim (c+c') o o'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, by rw [h.2.2, h'.2.2]; omega⟩
def ini (z : G) : Orb := ⟨z, 0, 0, 0⟩
theorem run_after (n t : Nat) (z : G) (h : need n z ≤ t) : Sim (n - dv n z) (run t (ini z)) (run (t - dv n z) (ini (Tn n z))) := by
  induction n generalizing t z with
  | zero => exact ⟨rfl, rfl, by simp [Tn, dv]⟩
  | succ n ih =>
    by_cases hz : Even z
    · simp only [need, hz, if_true] at h
      obtain ⟨j, rfl⟩ : ∃ j, t = j+1 := ⟨t-1, by omega⟩
      have k := ih j (T z) (by omega)
      have s : Sim 0 (stp (ini z)) (ini (T z)) := by simp [Sim, stp, ini, hz, T]
      have := (s.run j).trans k
      simp only [Tn, dv, hz, if_true, run]
      rw [show n+1-(1+dv n (T z)) = 0 + (n - dv n (T z)) by omega, show j+1-(1+dv n (T z)) = j - dv n (T z) by omega]
      exact this
    · simp only [need, hz, if_false] at h
      obtain ⟨j, rfl⟩ : ∃ j, t = j+3 := ⟨t-3, by omega⟩
      have k := ih (j+3) (T z) (by omega)
      have l := dv_le n (T z)
      have hm := half3_spec hz
      have pa : T z = p*(p*(p*half3 z)) := by simp only [T, hz, if_false]; rw [← hm]; grind
      have s : Sim 1 (run 3 (ini z)) (run 3 (ini (T z))) := by
        have e1 : run 3 (ini z) = ⟨half3 z, 0, 1, κ*(κ*(κ*(3*0+1)))⟩ := by simp [run, stp, ini, hz]
        have e2 : run 3 (ini (T z)) = ⟨half3 z, 0, 0, κ*(κ*(κ*0))⟩ := by
          rw [pa]; simp [run, stp, ini, even_yes, dim_p]
        rw [e1, e2]; exact ⟨rfl, rfl, rfl⟩
      have := (s.run j).trans k
      simp only [Tn, dv, hz, if_false, Nat.zero_add]
      rw [show n+1-dv n (T z) = 1 + (n - dv n (T z)) by omega]
      exact this
theorem decided_state (d : G) (t : Nat) (z : G) (h : Decided d t z) :
    (orb 0 0 z t).v = (orb d 0 z t).v ∧ (orb 0 0 z t).r = (orb d 0 z t).r ∧ (orb 0 0 z t).m = (orb d 0 z t).m := by
  obtain ⟨n, h1, h2, h3, h4⟩ := h
  have a := run_after n t z h3; have b := run_after n t (z+d) h4
  rw [← h1, ← h2] at b
  rw [orb_run, orb_run, show z + 0 = z by grind]
  exact ⟨a.1.trans b.1.symm, a.2.1.trans b.2.1.symm, a.2.2.trans b.2.2.symm⟩

theorem q_ge (d : G) (n t : Nat) (z : G) : Lo n (orb 0 0 z t) (orb d 0 z t) ≤ Tree.q f0 f1 (FuD d) n (t, z) := by
  induction n generalizing t z with
  | zero =>
    simp only [Tree.q]
    by_cases h : FuD d (t, z)
    · obtain ⟨a, b, c⟩ := decided_state d t z h
      rw [if_pos h]; unfold Lo
      rw [if_pos b, c, a]; unfold Lp lv; simp
    · rw [if_neg h]; exact Lo_le1 _ _ _
  | succ n ih =>
    have := Lo_step (a := 0) (b := d) (P := 0) (Q := 0) (t := t) (z := z) n
    have h1 := ih (t+1) z; have h2 := ih (t+1) (z+p^t)
    simp only [Tree.q, f0, f1]; grind

/-! binomial coefficients -/
def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => bin n k + bin n (k+1)
theorem bin_big (n k : Nat) (h : n < k) : bin n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩; rfl
  | succ n ih => obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩; simp [bin, ih j (by omega), ih (j+1) (by omega)]
theorem bin_0 (n : Nat) : bin n 0 = 1 := by cases n <;> rfl
theorem bin_nn (n : Nat) : bin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bin, ih, bin_big n (n+1) (by omega)]
theorem bin_sym (s : Nat) : ∀ i j, i + j = s → bin s i = bin s j := by
  induction s with
  | zero => intro i j h; rw [show i = 0 by omega, show j = 0 by omega]
  | succ s ih =>
    intro i j h
    cases i with
    | zero => rw [show j = s+1 by omega, bin_0, bin_nn]
    | succ i => cases j with
      | zero => rw [show i+1 = s+1 by omega, bin_0, bin_nn]
      | succ j => simp only [bin]; rw [ih i (j+1) (by omega), ih (i+1) j (by omega)]; omega
theorem bin_abs (n k : Nat) : (k+1)*bin (n+1) (k+1) = (n+1)*bin n k := by
  induction n generalizing k with
  | zero => cases k with
    | zero => rfl
    | succ k => simp [bin]
  | succ n ih => cases k with
    | zero => have := ih 0; rw [bin_0] at this; rw [show bin (n+1+1) (0+1) = bin (n+1) 0 + bin (n+1) (0+1) from rfl, bin_0]; omega
    | succ k =>
      have a := ih k; have b := ih (k+1)
      rw [show bin (n+1+1) (k+1+1) = bin (n+1) (k+1) + bin (n+1) (k+1+1) from rfl]
      have c : bin (n+1) (k+1) = bin n k + bin n (k+1) := rfl
      grind
/-- law of the lazy walk: ll j i · 4^j = C(2j, j+i) -/
def ll (j i : Nat) : Nat := bin (2*j) (j+i)
theorem ll_s (j i : Nat) : ll (j+1) (i+1) = ll j i + 2*ll j (i+1) + ll j (i+2) := by
  unfold ll; rw [show 2*(j+1) = 2*j+1+1 by omega, show j+1+(i+1) = j+i+1+1 by omega]; simp only [bin]
  rw [show j+i+1+1 = j+(i+2) by omega, show j+i+1 = j+(i+1) by omega]; omega
theorem ll_0 (j : Nat) : ll (j+1) 0 = 2*ll j 0 + 2*ll j 1 := by
  unfold ll; rw [show 2*(j+1) = 2*j+1+1 by omega, show j+1+0 = j+1 by omega]; simp only [bin]
  cases j with
  | zero => rfl
  | succ j =>
    simp only [bin]
    have := bin_sym (2*(j+1)) j (j+1+1) (by omega)
    have e : bin (2*(j+1)+1) (j+1) = bin (2*(j+1)) j + bin (2*(j+1)) (j+1) := rfl
    simp only [Nat.add_zero]; omega
/-- cumulative sum -/
def Dd (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Dd j n + ll j n + ll j (n+1)
theorem Dd_rec (j n : Nat) : Dd (j+1) (n+1) = Dd j (n+2) + 2*Dd j (n+1) + Dd j n := by
  induction n with
  | zero => simp only [Dd]; rw [ll_0, ll_s]; simp only [Nat.zero_add, Nat.reduceAdd]; omega
  | succ n ih => rw [Dd, ih, ll_s, ll_s]; simp only [Dd, Nat.add_assoc, Nat.reduceAdd]; omega
def p4' : Nat → Rat
  | 0 => 1
  | n+1 => 4*p4' n
theorem Sv_Dd (J n : Nat) : Sv J n * p4' J = (Dd J n : Nat) := by
  induction J generalizing n with
  | zero =>
    cases n with
    | zero => simp [Sv, Dd]; try grind
    | succ n =>
      have : Dd 0 (n+1) = 1 := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Dd, ih]; simp [ll, bin]
      rw [this]; simp only [Sv, p4']; grind
  | succ J ih =>
    cases n with
    | zero => simp [Sv, Dd]; try grind
    | succ n =>
      have a := ih n; have b := ih (n+1); have c := ih (n+2)
      rw [Dd_rec, Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul]; simp only [Sv, p4']; grind
/-- the proportion of walks that do not return to 0 in m jumps is C(2m,m)/4^m -/
theorem h0_bin (m : Nat) : h0 m * p4' m = (bin (2*m) m : Nat) := by
  cases m with
  | zero => simp [h0, p4', bin]; try grind
  | succ m =>
    have a := Sv_Dd m 1
    have : bin (2*(m+1)) (m+1) = 2*Dd m 1 := by
      have := ll_0 m; unfold ll at this; simp only [Nat.add_zero] at this; rw [this]; simp [Dd, ll]; omega
    rw [this, Rat.natCast_mul]; simp only [h0, p4']; grind
theorem p4_cast (m : Nat) : p4' m = ((4^m:Nat):Rat) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [p4', ih, Nat.pow_succ, Rat.natCast_mul]; grind

/-- **Theorem 11** (Theorem 6.1 of the paper). For every d ≠ 0 and every k, with m = ⌊(k+2)/3⌋: 1 - f_k(d) ≥ C(2m,m)/4^m. -/
theorem theorem11 (d : G) (hd : d ≠ 0) (k : Nat) :
    2^k * bin (2*((k+2)/3)) ((k+2)/3) ≤ 4^((k+2)/3) * (2^k - decided d k) := by
  have h := q_ge d k 0 0
  have h2 := qD_count d k 0 0
  rw [Nat.zero_add] at h2
  have e : Lo k (orb 0 0 0 0) (orb d 0 0 0) = h0 ((k+2)/3) := by
    have : (0:G) + 0 ≠ 0 + d := by intro h; apply hd; grind
    simp only [Lo, orb, if_true, lv, Lp, this, if_false, m3, Nat.sub_zero, Nat.add_zero]
  rw [e] at h
  generalize (k+2)/3 = m at *
  have hb := h0_bin m
  rw [p4_cast] at hb
  have hw := w2_pos k; have hw2 := w2_cast k; have hle := decided_le d k
  have h4 : ((2^k - decided d k : Nat):Rat) = w2 k - ((decided d k:Nat):Rat) := by
    have : ((2^k - decided d k + decided d k : Nat):Rat) = ((2^k:Nat):Rat) := by rw [Nat.sub_add_cancel hle]
    rw [Rat.natCast_add] at this; rw [hw2]; grind
  have h5 : Tree.q f0 f1 (FuD d) k (0,0) * w2 k = w2 k - ((decided d k:Nat):Rat) := by rw [h2]; rfl
  have h6 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hw)
  have p0 : (0:Rat) ≤ ((4^m:Nat):Rat) := by exact_mod_cast Nat.zero_le _
  have h7 := Rat.mul_le_mul_of_nonneg_left h6 p0
  have : ((2^k * bin (2*m) m : Nat):Rat) ≤ ((4^m * (2^k - decided d k) : Nat):Rat) := by
    rw [Rat.natCast_mul, Rat.natCast_mul, h4, ← hw2, ← hb, ← h5]; grind
  exact_mod_cast this
theorem bin_sqrt (m : Nat) (hm : 1 ≤ m) : (4^m)*(4^m) ≤ 4*m*(bin (2*m) m*bin (2*m) m) := by
  induction hm with
  | refl => decide
  | @step m hm ih =>
    rw [Nat.succ_eq_add_one]
    have a : bin (2*(m+1)) (m+1) = 2*bin (2*m+1) (m+1) := by
      rw [show 2*(m+1) = 2*m+1+1 by omega]; simp only [bin]
      have := bin_sym (2*m+1) m (m+1) (by omega)
      simp only [bin] at this; omega
    have b := bin_abs (2*m) m
    generalize bin (2*(m+1)) (m+1) = x at *; generalize bin (2*m+1) (m+1) = y at *; generalize bin (2*m) m = c at *
    subst a
    rw [Nat.pow_succ]; generalize 4^m = q at *
    -- (m+1) * (4 (m+1) (2y)^2) = 16 (2m+1)^2 c^2 ≥ 64 m (m+1) c^2
    have k1 : (m+1)*(4*(m+1)*(2*y*(2*y))) = 16*(((2*m+1)*c)*((2*m+1)*c)) := by rw [← b]; grind
    have k2 : (m+1)*(q*4*(q*4)) ≤ 16*((m+1)*(4*m*(c*c))) := by
      have := Nat.mul_le_mul_left (m+1) ih; grind
    have k3 : 16*(((2*m+1)*c)*((2*m+1)*c)) = 16*((m+1)*(4*m*(c*c))) + 16*(c*c) := by grind
    exact Nat.le_of_mul_le_mul_left (show (m+1)*(q*4*(q*4)) ≤ (m+1)*(4*(m+1)*(2*y*(2*y))) by omega) (by omega)
/-- **Corollary.** 1 - f_k(d) ≥ 1/(2√m) with m = ⌊(k+2)/3⌋, written without roots -/
theorem theorem11_sqrt (d : G) (hd : d ≠ 0) (k : Nat) (hk : 1 ≤ k) :
    2^k*2^k ≤ 4*((k+2)/3)*((2^k - decided d k)*(2^k - decided d k)) := by
  have h := theorem11 d hd k
  have b := bin_sqrt ((k+2)/3) (by omega)
  generalize (k+2)/3 = m at *; generalize 2^k - decided d k = y at *; generalize 2^k = x at *
  generalize bin (2*m) m = c at *
  have hq : 0 < 4^m := Nat.pow_pos (by omega)
  generalize 4^m = q at *
  have k1 := Nat.mul_le_mul h h
  have k2 := Nat.mul_le_mul_left (x*x) b
  have k3 := Nat.mul_le_mul_left (4*m) k1
  exact Nat.le_of_mul_le_mul_left (show q*q*(x*x) ≤ q*q*(4*m*(y*y)) by grind) (Nat.mul_pos hq hq)
end G
#print axioms G.theorem11
#print axioms G.theorem11_sqrt

/-! ### Upper bound C/√k. Abstract part -/
namespace Tree
open Classical
variable {S : Type} {f g : S → S} {Fu Go : S → Prop}
/-- after n steps V ≤ G on every path -/
def Descends (f g : S → S) (V : S → Rat) (G : Rat) : Nat → S → Prop
  | 0, s => V s ≤ G
  | n+1, s => Descends f g V G n (f s) ∧ Descends f g V G n (g s)
theorem blockq (V : S → Rat) (G Y A : Rat) (hY : 0 ≤ Y) (ass : ∀ s, Fu s → Fu (f s) ∧ Fu (g s)) (j : Nat)
    (H : ∀ s, V s ≤ G → q f g Fu j s * A ≤ Y) (K : Nat) (s : S) (hs : Descends f g V G K s) :
    q f g Fu (K+j) s * A ≤ Y*(1 - bo K s f g Fu) := by
  induction K generalizing s with
  | zero =>
    rw [Nat.zero_add]
    by_cases h : Fu s
    · have h1 := q_fu ass j s h
      have h2 : bo 0 s f g Fu = 1 := by simp [bo, Arr, h, Tree.h]
      rw [h1, h2]; grind
    · have h2 : bo 0 s f g Fu = 0 := by simp [bo, Arr, h]
      have := H s hs; rw [h2]; grind
  | succ K ih =>
    rw [show K+1+j = (K+j)+1 by omega]; simp only [q]
    have h1 := ih _ hs.1; have h2 := ih _ hs.2
    have h4 := Rat.mul_le_mul_of_nonneg_left (bo_succ (f := f) (g := g) (Fu := Fu) K s) hY
    grind
/-- **Quantitative abstract lemma.** V ≥ 0 decreases on average by at least 1 per step while V < N, outside the
    good states; from the good states merging can be reached in K steps, after which V ≤ G. Then the unmerged proportion
    after N steps is at most (V + b)/N. -/
theorem fast_bound (V : S → Rat) (hV : ∀ s, 0 ≤ V s) (ass : ∀ s, Fu s → Fu (f s) ∧ Fu (g s)) (N K : Nat) (G b : Rat)
    (hG : 0 ≤ G) (hb0 : (K:Rat) ≤ b) (hb : (1 - h K)*(G + (K:Rat)) ≤ h K * b)
    (goodStates : ∀ s, Go s → Arr f g Fu K s ∧ Descends f g V G K s)
    (sup : ∀ s, ¬ Fu s → ¬ Go s → (N:Rat) ≤ V s ∨ V (f s) + V (g s) ≤ 2*V s - 2) (n : Nat) (hn : n ≤ N) (s : S) :
    q f g Fu n s * (N:Rat) ≤ V s + b + ((N:Rat) - (n:Rat)) := by
  have hN : (0:Rat) ≤ (N:Rat) := by exact_mod_cast Nat.zero_le _
  have hK : (0:Rat) ≤ (K:Rat) := by exact_mod_cast Nat.zero_le _
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    have hn' : (n:Rat) ≤ (N:Rat) := by exact_mod_cast hn
    have v := hV s
    have ql := q_le (f := f) (g := g) (Fu := Fu) n s
    have qN := Rat.mul_le_mul_of_nonneg_right ql.2 hN
    by_cases hF : Fu s
    · rw [q_fu ass n s hF]; grind
    by_cases hg : Go s
    · obtain ⟨a, d⟩ := goodStates s hg
      by_cases hnK : n < K
      · have : (n:Rat) ≤ (K:Rat) := by exact_mod_cast Nat.le_of_lt hnK
        grind
      · obtain ⟨j, rfl⟩ : ∃ j, n = K+j := ⟨n-K, by omega⟩
        rw [Rat.natCast_add] at *
        have hh := h_pos K
        have hbo : bo K s f g Fu = h K := by simp [bo, a]
        by_cases hK0 : K = 0
        · subst hK0; exact absurd a hF
        have k := blockq V G (G + b + ((N:Rat) - (j:Rat))) (N:Rat) (by grind) ass j
          (fun s' hs' => by have := ih j (by omega) (by omega) s'; grind) K s d
        rw [hbo] at k
        have k2 := Rat.mul_nonneg (Rat.le_of_lt hh.1) (show 0 ≤ (N:Rat) - ((K:Rat) + (j:Rat)) by grind)
        grind
    · rcases sup s hF hg with h1 | h1
      · grind
      · cases n with
        | zero => grind
        | succ n =>
          have a := ih n (by omega) (by omega) (f s); have b := ih n (by omega) (by omega) (g s)
          rw [Rat.natCast_add] at *
          simp only [q]; grind
end Tree

namespace G
open Classical
/-! ### Sums of the waiting times -/
theorem Val_unique {a b : Nat} {c : G} (h : Val a c) (h' : Val b c) : a = b := by
  have k1 := vt_lt (a+b+1) a c (by omega) h; have k2 := vt_lt (a+b+1) b c (by omega) h'; omega
theorem factor_two2 : ∀ n, 1 ≤ n → ∃ j q, q % 2 = 1 ∧ n = 2^j*q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : n % 2 = 1
    · exact ⟨0, n, h, by simp⟩
    · obtain ⟨j, q, h1, h2⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨j+1, q, h1, by rw [Nat.pow_succ]; have : n = n/2*2 := by omega
                            rw [this, h2]; grind⟩
theorem av_form (j q : Nat) (hq : q % 2 = 1) : av (2^j*q) = 4+2*j := by
  have h1 : 1 ≤ 2^j*q := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  refine Val_unique (av_spec _ h1).2.2 ?_
  cases j with
  | zero => obtain ⟨m, rfl⟩ : ∃ m, q = 2*m+1 := ⟨q/2, by omega⟩
            simpa using clock1_odd m
  | succ j => exact clock1_even (j+1) _ q (by omega) hq rfl
theorem av_double (n : Nat) (h : 1 ≤ n) : av (2*n) = av n + 2 := by
  obtain ⟨j, q, hq, rfl⟩ := factor_two2 n h
  rw [show 2*(2^j*q) = 2^(j+1)*q by grind, av_form _ _ hq, av_form _ _ hq]; omega
theorem av_odd (n : Nat) : av (2*n+1) = 4 := by have := av_form 0 (2*n+1) (by omega); simpa using this
noncomputable def Sa : Nat → Nat
  | 0 => 0
  | n+1 => Sa n + av (n+1)
theorem Sa_double (n : Nat) : Sa (2*n) = 6*n + Sa n := by
  induction n with
  | zero => rfl
  | succ n ih => 
    rw [show 2*(n+1) = 2*n+1+1 by omega]; simp only [Sa]
    rw [ih, av_odd, show 2*n+1+1 = 2*(n+1) by omega, av_double _ (by omega)]; omega
/-- the sum of v₂(n) up to n is linear -/
theorem Sa_le (n : Nat) : Sa n ≤ 6*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [Sa]
    · by_cases h : n % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
        have := ih m (by omega); rw [Sa_double]; omega
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
        have := ih m (by omega); simp only [Sa]; rw [Sa_double, av_odd]; omega
/-- maximal waiting time at level n -/
noncomputable def ww (n : Nat) : Nat := if n = 0 then 0 else 2*av n+4
theorem ww_le (n : Nat) : ww n ≤ 4*n+8 := by
  unfold ww; split
  · omega
  · have := (av_spec n (by omega)).2.1; omega
noncomputable def DD (n : Nat) : Nat := 24 + 2*(ww (n-1) + 2*ww n + ww (n+1))
noncomputable def Ds : Nat → Nat
  | 0 => 0
  | n+1 => Ds n + DD (n+1)
noncomputable def Sw : Nat → Nat
  | 0 => 0
  | n+1 => Sw n + ww (n+1)
theorem Sw_eq (n : Nat) : Sw n = 2*Sa n + 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Sw, Sa, ih, ww]; rw [if_neg (by omega)]; omega
theorem Ds_eq (n : Nat) : Ds (n+1) + 2*ww (n+1) + 2*ww 1 = 24*(n+1) + 6*Sw (n+1) + 2*Sw (n+2) := by
  induction n with
  | zero => simp [Ds, DD, Sw, show ww 0 = 0 from rfl]; omega
  | succ n ih =>
    rw [Ds, DD, show n+1+1-1 = n+1 from rfl]; simp only [Sw, Nat.add_assoc, Nat.reduceAdd] at *; omega
theorem Ds_le (n : Nat) : Ds n ≤ 152*(n+1) := by
  cases n with
  | zero => simp [Ds]
  | succ n =>
    have := Ds_eq n; have a := Sw_eq (n+1); have b := Sw_eq (n+2); have := Sa_le (n+1); have := Sa_le (n+2); omega
/-- concave level part, frozen from M on -/
noncomputable def uu (M : Nat) : Nat → Rat
  | 0 => 0
  | n+1 => uu M n - (if n < M then ((Ds n:Nat):Rat) else 0)
theorem uu_ge (M n : Nat) : -(152*(M:Rat)*(n:Rat)) ≤ uu M n ∧ uu M n ≤ 0 := by
  induction n with
  | zero => simp only [uu]; grind
  | succ n ih =>
    simp only [uu]; rw [Rat.natCast_add]
    have hM : (0:Rat) ≤ (M:Rat) := by exact_mod_cast Nat.zero_le _
    split
    · rename_i h
      have h1 : Ds n ≤ 152*M := Nat.le_trans (Ds_le n) (Nat.mul_le_mul_left _ h)
      have h2 : ((Ds n:Nat):Rat) ≤ ((152*M:Nat):Rat) := by exact_mod_cast h1
      rw [Rat.natCast_mul] at h2
      have h3 : (0:Rat) ≤ ((Ds n:Nat):Rat) := by exact_mod_cast Nat.zero_le _
      grind
    · grind
theorem uu_conc (M n : Nat) (h : n+1 < M) : uu M n + uu M (n+2) + ((DD (n+1):Nat):Rat) = 2*uu M (n+1) := by
  simp only [uu]; rw [if_pos (by omega), if_pos h, Ds, Rat.natCast_add]; grind
end G

namespace G
open Classical
/-! ### The function U: waiting time counted one unit per digit, plus the concave part -/
noncomputable def ee (a b : Nat) : Rat := ((ww a:Nat):Rat) + ((ww b:Nat):Rat)
noncomputable def G1 (M a b : Nat) : Rat := 3/4*uu M a + 1/4*uu M b + ee a b + 7/2
noncomputable def G2 (M a b : Nat) : Rat := 1/2*uu M a + 1/2*uu M b + ee a b + 5
noncomputable def clu (o o' : Orb) : Rat :=
  if lv o.m o'.m = 0 then 0 else (tau (av (lv o.m o'.m)) (sc o o') : Nat)
noncomputable def U0 (M : Nat) (o o' : Orb) : Rat :=
  if o.r = 0 then
    (if o'.r = 0 then uu M (lv o.m o'.m) + clu o o'
     else if o'.r = 1 then G1 M (lv o.m o'.m) (lv (o.m+1) o'.m)
     else G2 M (lv o.m o'.m) (lv (o.m+1) o'.m))
  else if o'.r = 0 then
    (if o.r = 1 then G1 M (lv o.m o'.m) (lv o.m (o'.m+1)) else G2 M (lv o.m o'.m) (lv o.m (o'.m+1)))
  else if o.r = o'.r then 0
  else if o.r = 1 then G1 M (lv o.m o'.m) (lv (o.m+1) o'.m) + 1
  else G1 M (lv o.m o'.m) (lv o.m (o'.m+1)) + 1
theorem clu_sym (o o' : Orb) : clu o o' = clu o' o := by
  unfold clu; rw [lv_sym o'.m o.m]
  split
  · rfl
  · rename_i h
    have : sc o o' = sc o' o := by
      unfold sc; unfold lv at h
      by_cases h1 : o.m ≤ o'.m
      · rw [if_pos h1, if_neg (by omega)]
      · rw [if_neg h1, if_pos (by omega)]
    rw [this]
theorem U0_sym (M : Nat) (o o' : Orb) (h : o.r ≤ 2) (h' : o'.r ≤ 2) : U0 M o o' = U0 M o' o := by
  obtain ⟨v, r, m, P⟩ := o; obtain ⟨v', r', m', P'⟩ := o'
  have hc := clu_sym ⟨v, r, m, P⟩ ⟨v', r', m', P'⟩
  unfold U0; simp only at *
  rw [hc, lv_sym m m', lv_sym (m+1) m', lv_sym m (m'+1)]
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have : r' = 0 ∨ r' = 1 ∨ r' = 2 := by omega
  rcases ‹r = 0 ∨ r = 1 ∨ r = 2› with rfl | rfl | rfl <;> rcases ‹r' = 0 ∨ r' = 1 ∨ r' = 2› with rfl | rfl | rfl <;> simp
theorem clu_bd (o o' : Orb) : 0 ≤ clu o o' ∧ clu o o' ≤ ((ww (lv o.m o'.m):Nat):Rat) := by
  unfold clu ww; split
  · exact ⟨Rat.le_refl, by simp⟩
  · exact ⟨by exact_mod_cast Nat.zero_le _, by exact_mod_cast tau_le _ _⟩
theorem ee_nn (a b : Nat) : ((ww a:Nat):Rat) ≤ ee a b ∧ ((ww b:Nat):Rat) ≤ ee a b ∧ (0:Rat) ≤ ((ww a:Nat):Rat) ∧ (0:Rat) ≤ ((ww b:Nat):Rat) := by
  have h1 : (0:Rat) ≤ ((ww a:Nat):Rat) := by exact_mod_cast Nat.zero_le _
  have h2 : (0:Rat) ≤ ((ww b:Nat):Rat) := by exact_mod_cast Nat.zero_le _
  unfold ee; grind
theorem ee_sym (a b : Nat) : ee a b = ee b a := by unfold ee; grind

/-- U on the node -/
noncomputable def U (M : Nat) (a : G) (P : Rat) (b : G) (Q : Rat) (t : Nat) (z : G) : Rat :=
  if (orb a P z t).r = 1 ∧ (orb b Q z t).r = 1 then
    (U0 M (orb a P z (t+1)) (orb b Q z (t+1)) + U0 M (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)))/2 + 1
  else if (orb a P z t).r = 2 ∧ (orb b Q z t).r = 2 then
    (U0 M (orb a P z (t+2)) (orb b Q z (t+2)) + U0 M (orb a P (z+p^(t+1)) (t+2)) (orb b Q (z+p^(t+1)) (t+2))
     + U0 M (orb a P (z+p^t) (t+2)) (orb b Q (z+p^t) (t+2))
     + U0 M (orb a P (z+p^t+p^(t+1)) (t+2)) (orb b Q (z+p^t+p^(t+1)) (t+2)))/4 + 2
  else U0 M (orb a P z t) (orb b Q z t)
variable {a b : G} {P Q : Rat} {t : Nat} {z : G} (M : Nat)
theorem U_sym (a : G) (P : Rat) (b : G) (Q : Rat) (t : Nat) (z : G) : U M a P b Q t z = U M b Q a P t z := by
  have h := fun z t => U0_sym M (orb a P z t) (orb b Q z t) (orb_r2 ..) (orb_r2 ..)
  unfold U; simp only [h, and_comm]
theorem U_free (h : (orb a P z t).r = 0 ∨ (orb b Q z t).r = 0 ∨ (orb a P z t).r ≠ (orb b Q z t).r) :
    U M a P b Q t z = U0 M (orb a P z t) (orb b Q z t) := by
  unfold U; rw [if_neg (by omega), if_neg (by omega)]
theorem U22 (h : (orb a P z t).r = 2) (h' : (orb b Q z t).r = 2) :
    U M a P b Q (t+1) z + U M a P b Q (t+1) (z+p^t) = 2*U M a P b Q t z - 2 := by
  have e : z + p^t = z + p^t*1 := by grind
  have r1 : (orb a P z (t+1)).r = 1 := by simp [orb, stp, h]
  have r2 : (orb b Q z (t+1)).r = 1 := by simp [orb, stp, h']
  have r3 : (orb a P (z+p^t) (t+1)).r = 1 := by simp [orb, stp, e, (orb_rmP a P z t 1).1, h]
  have r4 : (orb b Q (z+p^t) (t+1)).r = 1 := by simp [orb, stp, e, (orb_rmP b Q z t 1).1, h']
  unfold U; simp only [h, h', r1, r2, r3, r4]
  simp; grind
theorem U11 (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 1) :
    U M a P b Q (t+1) z + U M a P b Q (t+1) (z+p^t) = 2*U M a P b Q t z - 2 := by
  have e : z + p^t = z + p^t*1 := by grind
  have r1 : (orb a P z (t+1)).r = 0 := by simp [orb, stp, h]
  have r3 : (orb a P (z+p^t) (t+1)).r = 0 := by simp [orb, stp, e, (orb_rmP a P z t 1).1, h]
  rw [U_free M (.inl r1), U_free M (.inl r3)]
  unfold U; rw [if_pos ⟨h, h'⟩]; grind
theorem U20 (h : (orb a P z t).r = 2) (h' : (orb b Q z t).r = 0) :
    U M a P b Q (t+1) z + U M a P b Q (t+1) (z+p^t) ≤ 2*U M a P b Q t z - 2 := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h' 1
  have g := orb_rmP a P z t 1
  rw [← e] at f g
  rw [U_free M (z := z) (t := t) (by omega)]
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  have es := ee_sym (lv (orb a P z t).m (orb b Q z t).m) (lv (orb a P z t).m ((orb b Q z t).m+1))
  by_cases hv : Even (orb b Q z t).v
  · have nv : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl.1 k hv
    rw [U_free M (z := z) (by simp [orb, stp, h', hv]), U_free M (z := z+p^t) (by simp only [orb, stp, f, nv]; simp [g.1, h])]
    simp [U0, orb, stp, h, h', f, g, hv, nv, lv_ss, G1, G2]; grind
  · have nv := fl.2 hv
    rw [U_free M (z := z) (by simp [orb, stp, h', hv, h]), U_free M (z := z+p^t) (by simp only [orb, stp, f, nv]; simp)]
    simp [U0, orb, stp, h, h', f, g, hv, nv, lv_ss, G1, G2]; grind
theorem U10 (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 0) :
    U M a P b Q (t+1) z + U M a P b Q (t+1) (z+p^t) ≤ 2*U M a P b Q t z - 2 := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h' 1
  have g := orb_rmP a P z t 1
  rw [← e] at f g
  rw [U_free M (z := z) (t := t) (by omega)]
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  have es := ee_sym (lv (orb a P z t).m (orb b Q z t).m) (lv (orb a P z t).m ((orb b Q z t).m+1))
  have en := ee_nn (lv (orb a P z t).m (orb b Q z t).m) (lv (orb a P z t).m ((orb b Q z t).m+1))
  by_cases hv : Even (orb b Q z t).v
  · have nv : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl.1 k hv
    rw [U_free M (z := z) (by simp [orb, stp, h', hv]), U_free M (z := z+p^t) (by simp [orb, stp, g.1, h])]
    have c := (clu_bd (orb a P z (t+1)) (orb b Q z (t+1))).2
    generalize hc : clu (orb a P z (t+1)) (orb b Q z (t+1)) = C at c
    have w : U0 M (orb a P z (t+1)) (orb b Q z (t+1)) = uu M (lv (orb a P z (t+1)).m (orb b Q z (t+1)).m) + C := by
      unfold U0; rw [hc]; simp [orb, stp, h, h', hv]
    rw [w]
    simp [orb, stp, h, h', hv] at c
    simp [U0, orb, stp, h, h', f, g, hv, nv, lv_ss, G1, G2]; grind
  · have nv := fl.2 hv
    rw [U_free M (z := z) (by simp [orb, stp, h]), U_free M (z := z+p^t) (by simp [orb, stp, g.1, h])]
    have c := (clu_bd (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1))).2
    generalize hc : clu (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) = C at c
    have w : U0 M (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) = uu M (lv (orb a P (z+p^t) (t+1)).m (orb b Q (z+p^t) (t+1)).m) + C := by
      unfold U0; rw [hc]; simp only [orb, stp, f, nv, g.1, h]; simp
    rw [w]
    have m1 : (orb a P (z+p^t) (t+1)).m = (orb a P z t).m := by simp [orb, stp, g.1, g.2.1, h]
    have m2 : (orb b Q (z+p^t) (t+1)).m = (orb b Q z t).m := by simp only [orb, stp, f, nv]; simp
    rw [m1, m2] at c ⊢
    simp [U0, orb, stp, h, h', hv, lv_ss, G1, G2]; grind
theorem U12 (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 2) :
    U M a P b Q (t+1) z + U M a P b Q (t+1) (z+p^t) ≤ 2*U M a P b Q t z - 2 := by
  have e : z + p^t = z + p^t*1 := by grind
  have g := orb_rmP a P z t 1
  have g' := orb_rmP b Q z t 1
  rw [← e] at g g'
  rw [U_free M (z := z) (t := t) (by omega), U_free M (by simp [orb, stp, h]), U_free M (by simp [orb, stp, h, g.1])]
  simp [U0, orb, stp, h, h', g.1, g.2.1, g'.1, g'.2.1]; grind

theorem U0_free (v v' : G) (m m' : Nat) (P Q : Rat) :
    U0 M ⟨v,0,m,P⟩ ⟨v',0,m',Q⟩ = uu M (lv m m') + clu ⟨v,0,m,P⟩ ⟨v',0,m',Q⟩ := by
  simp [U0]
theorem clu_pos (v v' : G) (m n : Nat) (P Q : Rat) (hn : 1 ≤ n) :
    clu ⟨v,0,m,P⟩ ⟨v',0,m+n,Q⟩ = ((tau (av n) (v' - 3^n*v) : Nat):Rat) := by
  have : lv m (m+n) = n := by unfold lv; omega
  unfold clu sc; simp only [this]; rw [if_neg (by omega), if_pos (by omega), show m+n-m = n by omega]
theorem clu_0 (v v' : G) (m : Nat) (P Q : Rat) : clu ⟨v,0,m,P⟩ ⟨v',0,m,Q⟩ = 0 := by simp [clu, lv]
theorem uchildP {ζ : G} (h : (orb a P ζ t).r = 0) (h' : (orb b Q ζ t).r = 0)
    (e : Even (orb a P ζ t).v) (e' : Even (orb b Q ζ t).v) :
    U M a P b Q (t+1) ζ = U0 M ⟨halve (orb a P ζ t).v, 0, (orb a P ζ t).m, κ*(orb a P ζ t).P⟩
      ⟨halve (orb b Q ζ t).v, 0, (orb b Q ζ t).m, κ*(orb b Q ζ t).P⟩ := by
  rw [U_free M (by simp [orb, stp, h, e])]; simp [orb, stp, h, h', e, e']
noncomputable def ramu (x y : G) (m m' : Nat) (P Q : Rat) (w : G) : Rat :=
  U0 M ⟨half3 (x + 3^m*w), 0, m+1, κ*(κ*(κ*(3*P+1)))⟩ ⟨half3 (y + 3^m'*w), 0, m'+1, κ*(κ*(κ*(3*Q+1)))⟩
theorem uchildD {ζ : G} (h : (orb a P ζ t).r = 0) (h' : (orb b Q ζ t).r = 0)
    (e : ¬ Even (orb a P ζ t).v) (e' : ¬ Even (orb b Q ζ t).v) :
    U M a P b Q (t+1) ζ = (ramu M (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P 0
     + ramu M (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P (p^2)
     + ramu M (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P p
     + ramu M (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P (p+p^2))/4 + 2 := by
  have r1 : (orb a P ζ (t+1)).r = 2 := by simp [orb, stp, h, e]
  have r2 : (orb b Q ζ (t+1)).r = 2 := by simp [orb, stp, h', e']
  unfold U; rw [if_neg (by omega), if_pos ⟨r1, r2⟩]
  have e0 : ζ = ζ + p^t*(p*0) := by grind
  have e1 : ζ + p^(t+1+1) = ζ + p^t*(p*p) := by grind
  have e2 : ζ + p^(t+1) = ζ + p^t*(p*1) := by grind
  have e3 : ζ + p^(t+1) + p^(t+1+1) = ζ + p^t*(p*(1+p)) := by grind
  have a0 := orb3 h e 0; have b0 := orb3 h' e' 0
  rw [← e0] at a0 b0
  rw [show t+1+2 = t+3 by omega, e3, e1, e2, a0, b0, orb3 h e, orb3 h' e', orb3 h e, orb3 h' e', orb3 h e, orb3 h' e']
  rw [show p*(0:G) = 0 by decide, show p*p = p^2 by decide, show p*(1:G) = p by decide, show p*(1+p) = p+p^2 by decide]
  rfl
/-- same parity: cost of waiting. At level 0 it does not decrease (c = 2), otherwise it decreases by 1 per digit -/
theorem ueven (xe ye xo yo : G) (m n : Nat) (P Q : Rat)
    (he : Even xe) (he' : Even ye) (ho : ¬ Even xo) (hs : ye - 3^n*xe = yo - 3^n*xo) :
    U0 M ⟨halve xe, 0, m, κ*P⟩ ⟨halve ye, 0, m+n, κ*Q⟩ +
    ((ramu M xo yo m (m+n) P Q 0 + ramu M xo yo m (m+n) P Q (p^2) + ramu M xo yo m (m+n) P Q p + ramu M xo yo m (m+n) P Q (p+p^2))/4 + 2)
     ≤ 2*U0 M ⟨xe, 0, m, P⟩ ⟨ye, 0, m+n, Q⟩ + (if n = 0 then 2 else -2) ∧ clu ⟨xe, 0, m, P⟩ ⟨ye, 0, m+n, Q⟩ = clu ⟨xo, 0, m, P⟩ ⟨yo, 0, m+n, Q⟩ := by
  have L : lv m (m+n) = n := by unfold lv; omega
  have L' : lv (m+1) (m+n+1) = n := by unfold lv; omega
  unfold ramu; simp only [U0_free, L, L']
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.add_zero, clu_0, uu]
    refine ⟨?_, trivial⟩
    simp; grind
  · have hn : 1 ≤ n := by omega
    rw [if_neg (by omega)]
    obtain ⟨a1, _, a3⟩ := av_spec n hn
    have hc : Even (ye - 3^n*xe) := by
      obtain ⟨s, rfl⟩ := (even_iff _).1 he; obtain ⟨t, rfl⟩ := (even_iff _).1 he'
      exact (even_iff _).2 ⟨t - 3^n*s, by grind⟩
    have hd : halve ye - 3^n*halve xe = halve (ye - 3^n*xe) := by
      obtain ⟨s, rfl⟩ := (even_iff _).1 he; obtain ⟨t, rfl⟩ := (even_iff _).1 he'
      rw [show p*t - 3^n*(p*s) = p*(t - 3^n*s) by grind, dim_p, dim_p, dim_p]
    have k := clock (av n) n m xo yo (ye - 3^n*xe) a1 a3 ho (by rw [hs]; grind) hc
    have pp : ∀ w : G, (3:G)^(m+n)*w = 3^n*(3^m*w) := fun w => by grind
    have z0 : ∀ x : G, x + 3^m*0 = x := fun x => by grind
    have z1 : ∀ x : G, x + 3^n*(3^m*0) = x := fun x => by grind
    simp only [show m+n+1 = m+1+n by omega, clu_pos _ _ _ _ _ _ hn, hd, pp, z0, z1]
    refine ⟨?_, by rw [hs]⟩
    generalize tau (av n) (halve (ye - 3^n*xe)) = t1 at *
    generalize tau (av n) (ye - 3^n*xe) = t0 at *
    generalize tau (av n) (half3 yo - 3^n*half3 xo) = s1 at *
    generalize tau (av n) (half3 (yo + 3^n*(3^m*p)) - 3^n*half3 (xo + 3^m*p)) = s2 at *
    generalize tau (av n) (half3 (yo + 3^n*(3^m*p^2)) - 3^n*half3 (xo + 3^m*p^2)) = s3 at *
    generalize tau (av n) (half3 (yo + 3^n*(3^m*(p+p^2))) - 3^n*half3 (xo + 3^m*(p+p^2))) = s4 at *
    have k2 : ((4*t1 + (s1+s2+s3+s4) + 16 : Nat):Rat) ≤ ((8*t0:Nat):Rat) := by exact_mod_cast k
    have k3 : 4*(t1:Rat) + ((s1:Rat)+s2+s3+s4) + 16 ≤ 8*(t0:Rat) := by grind
    grind
theorem uchildM {ζ : G} (h : (orb a P ζ t).r = 0) (h' : (orb b Q ζ t).r = 0)
    (e : ¬ Even (orb a P ζ t).v) (e' : Even (orb b Q ζ t).v) :
    U M a P b Q (t+1) ζ = G2 M (lv ((orb a P ζ t).m+1) (orb b Q ζ t).m) (lv (orb a P ζ t).m (orb b Q ζ t).m) := by
  rw [U_free M (by simp [orb, stp, h', e'])]; simp [U0, orb, stp, h, h', e, e', lv_ss]
/-- both free: at level 0 U grows by at most a constant, at level 1 ≤ n < M it decreases -/
theorem U00 (h : (orb a P z t).r = 0) (h' : (orb b Q z t).r = 0) (hm : (orb a P z t).m ≤ (orb b Q z t).m)
    (hM : lv (orb a P z t).m (orb b Q z t).m < M) :
    U M a P b Q (t+1) z + U M a P b Q (t+1) (z+p^t) ≤ 2*U M a P b Q t z + (if (orb a P z t).m = (orb b Q z t).m then 34 else -2) := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h 1; have f' := orb_free h' 1
  rw [← e] at f f'
  have s1 : (orb a P (z+p^t) t).r = 0 := by rw [f]
  have s2 : (orb b Q (z+p^t) t).r = 0 := by rw [f']
  have fl := flip (v := (orb a P z t).v) (orb a P z t).m
  have fl' := flip (v := (orb b Q z t).v) (orb b Q z t).m
  rw [U_free M (z := z) (t := t) (by omega)]
  have E1 := uchildP M (ζ := z) h h'
  have E2 := uchildP M (ζ := z+p^t) s1 s2
  have O1 := uchildD M (ζ := z) h h'
  have O2 := uchildD M (ζ := z+p^t) s1 s2
  have M1 := uchildM M (ζ := z) h h'
  have M2 := uchildM M (ζ := z+p^t) s1 s2
  have M1' := uchildM M (ζ := z) h' h
  have M2' := uchildM M (ζ := z+p^t) s2 s1
  rw [f, f'] at E2 O2 M2 M2'
  have w1 := mk_eta h; have w2 := mk_eta h'
  generalize hx : (orb a P z t).v = x at *; generalize hy : (orb b Q z t).v = y at *
  generalize (orb a P z t).m = m at *; generalize (orb b Q z t).m = m' at *
  generalize (orb a P z t).P = P' at *; generalize (orb b Q z t).P = Q' at *
  obtain ⟨n, rfl⟩ : ∃ n, m' = m+n := ⟨m'-m, by omega⟩
  have hs : y - 3^n*x = (y + 3^(m+n)*1) - 3^n*(x + 3^m*1) := by grind
  rw [w1, w2]
  have L : lv m (m+n) = n := by unfold lv; omega
  rw [L] at hM
  have hcst : (if m = m+n then (34:Rat) else -2) = if n = 0 then 34 else -2 := by
    by_cases h : n = 0
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  rw [hcst]
  have hcst2 : (if n = 0 then (2:Rat) else -2) ≤ if n = 0 then 34 else -2 := by split <;> grind
  have active : G2 M (lv (m+1) (m+n)) (lv m (m+n)) + G2 M (lv (m+n+1) m) (lv (m+n) m)
     ≤ 2*U0 M ⟨x,0,m,P'⟩ ⟨y,0,m+n,Q'⟩ + (if n = 0 then 34 else -2) := by
    rw [U0_free, lv_sym (m+n) m, L]
    have c := (clu_bd ⟨x,0,m,P'⟩ ⟨y,0,m+n,Q'⟩).1
    cases n with
    | zero =>
      rw [show lv (m+1) (m+0) = 1 by unfold lv; omega, show lv (m+0+1) m = 1 by unfold lv; omega, if_pos rfl]
      have h1 : ((ww 1:Nat):Rat) ≤ ((12:Nat):Rat) := by exact_mod_cast ww_le 1
      have h2 : uu M 1 = 0 := by simp only [uu, Ds]; simp; grind
      have h3 : ((ww 0:Nat):Rat) = 0 := by simp [ww]
      unfold G2 ee; rw [h2, h3]; simp only [uu]; grind
    | succ n =>
      rw [show lv (m+1) (m+(n+1)) = n by unfold lv; omega, show lv (m+(n+1)+1) m = n+2 by unfold lv; omega, if_neg (by omega)]
      have := uu_conc M n hM
      have k : ((DD (n+1):Nat):Rat) = 24 + 2*(((ww n:Nat):Rat) + 2*((ww (n+1):Nat):Rat) + ((ww (n+2):Nat):Rat)) := by
        unfold DD; simp only [Nat.add_sub_cancel]; grind
      have a1 := ee_nn n (n+1); have a2 := ee_nn (n+2) (n+1)
      unfold G2 ee at *; grind
  by_cases hv : Even x <;> by_cases hv' : Even y
  · have nx : ¬ Even (x + 3^m*1) := fun h => fl.1 h hv
    have ny : ¬ Even (y + 3^(m+n)*1) := fun h => fl'.1 h hv'
    have k := (ueven M x y _ _ m n P' Q' hv hv' nx hs).1
    rw [E1 hv hv', O2 nx ny]; exact Rat.le_trans k (by grind)
  · have nx : ¬ Even (x + 3^m*1) := fun h => fl.1 h hv
    have ny : Even (y + 3^(m+n)*1) := fl'.2 hv'
    rw [U_sym M a P b Q (t+1) z, M1' hv' hv, M2 nx ny]; grind
  · have nx : Even (x + 3^m*1) := fl.2 hv
    have ny : ¬ Even (y + 3^(m+n)*1) := fun h => fl'.1 h hv'
    rw [M1 hv hv', U_sym M a P b Q (t+1) (z+p^t), M2' ny nx]; exact active
  · have nx : Even (x + 3^m*1) := fl.2 hv
    have ny : Even (y + 3^(m+n)*1) := fl'.2 hv'
    have k := ueven M _ _ x y m n P' Q' nx ny hv hs.symm
    rw [O1 hv hv', E2 nx ny]
    have k1 := k.1
    rw [U0_free M (x+3^m*1), k.2, ← U0_free] at k1; rw [Rat.add_comm]; exact Rat.le_trans k1 (by grind)
end G

namespace G
open Classical
/-! ### At level 0, above the threshold, W decreases by at least 18 per digit -/
theorem att0s (P Q : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : Fz.us ≤ P + Q) :
    Fz.F2 1 0 + Fz.F2 1 0 + (55/100*(7072/10000*(3*P+1)) + 7072/10000*Q)*Fz.R 1
      + (7072/10000*P + 55/100*(7072/10000*(3*Q+1)))*Fz.R 1 ≤ 2*(Fz.gg 0 + (P+Q)*Fz.R 0) - 36 := by
  unfold Fz.F2 Fz.E Fz.N Fz.gg Fz.us at *
  rw [show min 1 0 = 0 by omega, Fz.nR_succ 0]
  simp only [Fz.R, Fz.nR]
  grind
theorem even0s (xe ye xo yo : G) (m : Nat) (P Q : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hG : Fz.us ≤ P + Q) :
    W0 ⟨halve xe, 0, m, κ*P⟩ ⟨halve ye, 0, m, κ*Q⟩ +
    (ram xo yo m m P Q 0 + ram xo yo m m P Q (p^2) + ram xo yo m m P Q p + ram xo yo m m P Q (p+p^2))/4
     ≤ 2*W0 ⟨xe, 0, m, P⟩ ⟨ye, 0, m, Q⟩ - 36 := by
  have L : ∀ m, lv m m = 0 := by unfold lv; omega
  unfold ram; simp only [W0_free, L, clk_0]
  have g0 : Fz.gg 0 = 0 := by simp [Fz.gg, Fz.R, Fz.nR]; try grind
  rw [g0]
  simp only [Fz.R, Fz.us, κ] at *
  grind
theorem sup00s {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (orb a P z t).r = 0) (h' : (orb b Q z t).r = 0) (hm : (orb b Q z t).m = (orb a P z t).m)
    (hG : Fz.us ≤ (orb a P z t).P + (orb b Q z t).P) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z - 36 := by
  have e : z + p^t = z + p^t*1 := by grind
  have p1 := orb_P a P hP z t; have p2 := orb_P b Q hQ z t
  have f := orb_free h 1; have f' := orb_free h' 1
  rw [← e] at f f'
  have s1 : (orb a P (z+p^t) t).r = 0 := by rw [f]
  have s2 : (orb b Q (z+p^t) t).r = 0 := by rw [f']
  have fl := flip (v := (orb a P z t).v) (orb a P z t).m
  have fl' := flip (v := (orb b Q z t).v) (orb b Q z t).m
  rw [W_free (z := z) (t := t) (by omega)]
  have E1 := childP (ζ := z) h h'
  have E2 := childP (ζ := z+p^t) s1 s2
  have O1 := childD (ζ := z) h h'
  have O2 := childD (ζ := z+p^t) s1 s2
  have M1 := childM (ζ := z) h h'
  have M2 := childM (ζ := z+p^t) s1 s2
  have M1' := childM (ζ := z) h' h
  have M2' := childM (ζ := z+p^t) s2 s1
  rw [f, f'] at E2 O2 M2 M2'
  have w1 := mk_eta h; have w2 := mk_eta h'
  generalize hx : (orb a P z t).v = x at *; generalize hy : (orb b Q z t).v = y at *
  generalize (orb b Q z t).m = m' at *; generalize (orb a P z t).m = m at *
  generalize (orb a P z t).P = P' at *; generalize (orb b Q z t).P = Q' at *
  subst hm
  rw [w1, w2]
  have L : lv m' m' = 0 := by unfold lv; omega
  have L1 : lv (m'+1) m' = 1 := by unfold lv; omega
  have active : Fz.F2 1 0 + (55/100*(7072/10000*(3*P'+1)) + 7072/10000*Q')*Fz.R 1
     + (Fz.F2 1 0 + (55/100*(7072/10000*(3*Q'+1)) + 7072/10000*P')*Fz.R 1)
     ≤ 2*W0 ⟨x,0,m',P'⟩ ⟨y,0,m',Q'⟩ - 36 := by
    rw [W0_free, L, clk_0]
    have := att0s P' Q' p1 p2 hG; grind
  rw [L, L1] at M1 M2 M1' M2'
  by_cases hv : Even x <;> by_cases hv' : Even y
  · have nx : ¬ Even (x + 3^m'*1) := fun h => fl.1 h hv
    have ny : ¬ Even (y + 3^m'*1) := fun h => fl'.1 h hv'
    rw [E1 hv hv', O2 nx ny]; exact even0s x y _ _ m' P' Q' p1 p2 hG
  · have nx : ¬ Even (x + 3^m'*1) := fun h => fl.1 h hv
    have ny : Even (y + 3^m'*1) := fl'.2 hv'
    rw [W_sym a P b Q (t+1) z, M1' hv' hv, M2 nx ny]; grind
  · have nx : Even (x + 3^m'*1) := fl.2 hv
    have ny : ¬ Even (y + 3^m'*1) := fun h => fl'.1 h hv'
    rw [M1 hv hv', W_sym a P b Q (t+1) (z+p^t), M2' ny nx]; exact active
  · have nx : Even (x + 3^m'*1) := fl.2 hv
    have ny : Even (y + 3^m'*1) := fl'.2 hv'
    rw [O1 hv hv', E2 nx ny]
    have k1 := even0s (x+3^m'*1) (y+3^m'*1) x y m' P' Q' p1 p2 hG
    rw [W0_free (x+3^m'*1), clk_0] at k1; rw [W0_free x, clk_0]; rw [Rat.add_comm]; exact k1

/-! ### V = S·W + U -/
variable (M : Nat)
noncomputable def Ud (d : G) (s : Nat × G) : Rat := U M 0 0 d (nn d : Rat) s.1 s.2
noncomputable def V1 (d : G) (s : Nat × G) : Rat := 154*(M:Rat)*Wd d s + Ud M d s
theorem gu (n : Nat) : 2*(M:Rat)*(n:Rat) ≤ 154*(M:Rat)*Fz.gg n + uu M n := by
  have h1 := (uu_ge M n).1; have hM : (0:Rat) ≤ (M:Rat) := by exact_mod_cast Nat.zero_le _
  have h2 := Rat.mul_le_mul_of_nonneg_left (Fz.gg_ge n) (show 0 ≤ 154*(M:Rat) by grind)
  grind
theorem gu0 (n : Nat) : 0 ≤ 154*(M:Rat)*Fz.gg n + uu M n := by
  have h1 := gu M n
  have : (0:Rat) ≤ 2*(M:Rat)*(n:Rat) := by
    have hM : (0:Rat) ≤ (M:Rat) := by exact_mod_cast Nat.zero_le _
    exact Rat.mul_nonneg (by grind) (by exact_mod_cast Nat.zero_le _)
  grind
theorem F_ge (a b : Nat) : 3/4*Fz.gg a + 1/4*Fz.gg b ≤ Fz.F1 a b ∧ 1/2*Fz.gg a + 1/2*Fz.gg b ≤ Fz.F2 a b := by
  have := Fz.R_pos (min a b); have := Fz.nR_nn (min a b)
  unfold Fz.F1 Fz.F2 Fz.E Fz.N; grind
theorem combo (a b : Nat) : 0 ≤ 154*(M:Rat)*Fz.F1 a b + G1 M a b ∧ 0 ≤ 154*(M:Rat)*Fz.F2 a b + G2 M a b := by
  have hM : (0:Rat) ≤ 154*(M:Rat) := by have : (0:Rat) ≤ (M:Rat) := by exact_mod_cast Nat.zero_le _
                                        grind
  have h := F_ge a b
  have h1 := Rat.mul_le_mul_of_nonneg_left h.1 hM; have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hM
  have := gu0 M a; have := gu0 M b; have := ee_nn a b
  unfold G1 G2; grind
theorem V0_nn (o o' : Orb) (h : 0 ≤ o.P) (h' : 0 ≤ o'.P) : 0 ≤ 154*(M:Rat)*W0 o o' + U0 M o o' := by
  have hM : (0:Rat) ≤ 154*(M:Rat) := by have : (0:Rat) ≤ (M:Rat) := by exact_mod_cast Nat.zero_le _
                                        grind
  have h2 := Fz.R_pos (lv o.m o'.m)
  have wn : ∀ r, 0 ≤ wt r := by intro r; unfold wt; (repeat' split) <;> grind
  have h3 := Rat.mul_nonneg (wn o.r) h; have h4 := Rat.mul_nonneg (wn o'.r) h'
  have h5 := Rat.mul_nonneg hM (Rat.mul_nonneg (show 0 ≤ wt o.r*o.P + wt o'.r*o'.P by grind) (Rat.le_of_lt h2.1))
  have h6 := Rat.mul_nonneg hM (clk_nn o o'); have h7 := (clu_bd o o').1
  have c1 := combo M (lv o.m o'.m) (lv (o.m+1) o'.m); have c2 := combo M (lv o.m o'.m) (lv o.m (o'.m+1))
  have g := gu0 M (lv o.m o'.m)
  have n1 := Rat.mul_nonneg hM (N_nn (min (lv o.m o'.m) (lv (o.m+1) o'.m)))
  have n2 := Rat.mul_nonneg hM (N_nn (min (lv o.m o'.m) (lv o.m (o'.m+1))))
  unfold W0 U0
  generalize (wt o.r*o.P + wt o'.r*o'.P) * Fz.R (lv o.m o'.m) = A at *
  repeat' split
  all_goals grind
theorem V1_nn (d : G) (s : Nat × G) : 0 ≤ V1 M d s := by
  have := fun z t => V0_nn M (orb 0 0 z t) (orb d (nn d) z t) (orb_P _ _ (by grind) _ _) (orb_P _ _ (Q0 d) _ _)
  unfold V1 Wd Ud W U
  split
  · have a := this s.2 (s.1+1); have b := this (s.2+p^s.1) (s.1+1); grind
  · split
    · have a := this s.2 (s.1+2); have b := this (s.2+p^(s.1+1)) (s.1+2)
      have c := this (s.2+p^s.1) (s.1+2); have e := this (s.2+p^s.1+p^(s.1+1)) (s.1+2); grind
    · exact this _ _
/-- both free, level n: V ≥ 2 M n -/
theorem V_level {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (orb a P z t).r = 0) (h' : (orb b Q z t).r = 0) :
    2*(M:Rat)*((lv (orb a P z t).m (orb b Q z t).m:Nat):Rat) ≤ 154*(M:Rat)*W a P b Q t z + U M a P b Q t z := by
  have p1 := orb_P a P hP z t; have p2 := orb_P b Q hQ z t
  have hM : (0:Rat) ≤ 154*(M:Rat) := by have : (0:Rat) ≤ (M:Rat) := by exact_mod_cast Nat.zero_le _
                                        grind
  rw [W_free (.inl h), U_free M (.inl h), mk_eta h, mk_eta h', W0_free, U0_free]
  generalize (orb a P z t).v = v at *; generalize (orb b Q z t).v = v' at *
  generalize (orb a P z t).m = m at *; generalize (orb b Q z t).m = m' at *
  generalize (orb a P z t).P = P' at *; generalize (orb b Q z t).P = Q' at *
  have h6 := Rat.mul_nonneg hM (clk_nn ⟨v,0,m,P'⟩ ⟨v',0,m',Q'⟩); have h7 := (clu_bd ⟨v,0,m,P'⟩ ⟨v',0,m',Q'⟩).1
  have h5 := Rat.mul_nonneg hM (Rat.mul_nonneg (show 0 ≤ P'+Q' by grind) (Rat.le_of_lt (Fz.R_pos (lv m m')).1))
  have := gu M (lv m m')
  grind
/-- **V decreases on average by at least 1 per digit outside the good states, while V < M²** -/
theorem V_sup {a b : G} {P Q : Rat} {t : Nat} {z : G} (hM1 : 1 ≤ M) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : ¬ Good a P b Q t z) :
    ((M*M:Nat):Rat) ≤ 154*(M:Rat)*W a P b Q t z + U M a P b Q t z ∨
    (154*(M:Rat)*W a P b Q (t+1) z + U M a P b Q (t+1) z) + (154*(M:Rat)*W a P b Q (t+1) (z+p^t) + U M a P b Q (t+1) (z+p^t))
      ≤ 2*(154*(M:Rat)*W a P b Q t z + U M a P b Q t z) - 2 := by
  have hM : (1:Rat) ≤ (M:Rat) := by exact_mod_cast hM1
  have hS : (0:Rat) ≤ 154*(M:Rat) := by grind
  have w := Rat.mul_le_mul_of_nonneg_left (W_sup hP hQ hB) hS
  have r1 := orb_r2 a P z t; have r2 := orb_r2 b Q z t
  have c1 : (orb a P z t).r = 0 ∨ (orb a P z t).r = 1 ∨ (orb a P z t).r = 2 := by omega
  have c2 : (orb b Q z t).r = 0 ∨ (orb b Q z t).r = 1 ∨ (orb b Q z t).r = 2 := by omega
  have sy := U_sym M a P b Q
  have fine : U M a P b Q (t+1) z + U M a P b Q (t+1) (z+p^t) ≤ 2*U M a P b Q t z - 2 →
    (154*(M:Rat)*W a P b Q (t+1) z + U M a P b Q (t+1) z) + (154*(M:Rat)*W a P b Q (t+1) (z+p^t) + U M a P b Q (t+1) (z+p^t))
      ≤ 2*(154*(M:Rat)*W a P b Q t z + U M a P b Q t z) - 2 := by intro h; grind
  rcases c1 with h | h | h <;> rcases c2 with h' | h' | h'
  · by_cases hl : M ≤ lv (orb a P z t).m (orb b Q z t).m
    · left
      have k := V_level M hP hQ h h'
      have k2 : (M:Rat) ≤ ((lv (orb a P z t).m (orb b Q z t).m:Nat):Rat) := by exact_mod_cast hl
      have k3 := Rat.mul_le_mul_of_nonneg_left k2 (show 0 ≤ (M:Rat) by grind)
      have k4 := Rat.mul_nonneg (show 0 ≤ (M:Rat) by grind) (show 0 ≤ (M:Rat) by grind)
      rw [Rat.natCast_mul]; grind
    · right
      by_cases hm : (orb b Q z t).m = (orb a P z t).m
      · have hB' : Fz.us ≤ (orb a P z t).P + (orb b Q z t).P := by
          have := fun k => hB ⟨h, h', hm.symm, k⟩; grind
        have w := Rat.mul_le_mul_of_nonneg_left (sup00s hP hQ h h' hm hB') hS
        have k := U00 M h h' (by omega) (by omega)
        rw [if_pos hm.symm] at k; grind
      · apply fine
        by_cases hm2 : (orb a P z t).m ≤ (orb b Q z t).m
        · have k := U00 M h h' hm2 (by omega); rw [if_neg (by omega)] at k; grind
        · rw [sy, sy, sy]
          have k := U00 M h' h (by omega) (by rw [lv_sym]; omega); rw [if_neg hm] at k; grind
  · right; apply fine; rw [sy, sy, sy]; exact U10 M h' h
  · right; apply fine; rw [sy, sy, sy]; exact U20 M h' h
  · right; apply fine; exact U10 M h h'
  · right; apply fine; rw [U11 M h h']; exact Rat.le_refl
  · right; apply fine; exact U12 M h h'
  · right; apply fine; exact U20 M h h'
  · right; apply fine; rw [sy, sy, sy]; exact U12 M h' h
  · right; apply fine; rw [U22 M h h']; exact Rat.le_refl
end G

namespace G
open Classical
/-! ### From the good states merging comes within a bounded number of steps and divisions -/
/-- merging of the class within s.1 + g divisions -/
def Fg (d : G) (g : Nat) (s : Nat × G) : Prop := ∀ x, FuV (s.1+g) 0 d (s.2 + p^s.1*x)
theorem FuV_add {N : Nat} {a b z : G} (h : FuV N a b z) (j : Nat) : FuV (N+j) a b z := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [Vn_add, Vn_add, h1], by rw [od_add, od_add, h1, h2]⟩
theorem Fg_ass (d : G) (g : Nat) (s : Nat × G) (h : Fg d g s) : Fg d g (f0 s) ∧ Fg d g (f1 s) := by
  constructor <;> intro x
  · have := FuV_add (h (p*x)) 1; simp only [f0]
    rwa [show s.2 + p^s.1*(p*x) = s.2 + p^(s.1+1)*x by grind, show s.1+g+1 = s.1+1+g by omega] at this
  · have := FuV_add (h (1+p*x)) 1; simp only [f1]
    rwa [show s.2 + p^s.1*(1+p*x) = s.2 + p^s.1 + p^(s.1+1)*x by grind, show s.1+g+1 = s.1+1+g by omega] at this
theorem arrives_g (d : G) (g : Nat) (K : Nat) (t : Nat) (z x : G) (h : ∀ s, FuV (t+g) 0 d (z + p^t*(x + p^K*s))) :
    Tree.Arr f0 f1 (Fg d g) K (t, z) := by
  induction K generalizing t z x with
  | zero => intro s; have := h (s - x); rwa [show z + p^t*(x + p^0*(s-x)) = z + p^t*s by grind] at this
  | succ K ih =>
    by_cases hx : Even x
    · obtain ⟨y, rfl⟩ := (even_iff x).1 hx
      left; apply ih (t+1) z y; intro s; have := FuV_add (h s) 1
      rwa [show z + p^t*(p*y + p^(K+1)*s) = z + p^(t+1)*(y + p^K*s) by grind, show t+g+1 = t+1+g by omega] at this
    · have : Even (x - 1) := by unfold Even at *; simp; omega
      obtain ⟨y, hy⟩ := (even_iff _).1 this
      right; apply ih (t+1) (z + p^t) y; intro s; have := FuV_add (h s) 1
      rwa [show z + p^t*(x + p^(K+1)*s) = z + p^t + p^(t+1)*(y + p^K*s) by
        rw [show x = p*y + 1 by rw [← hy]; grind]; grind, show t+g+1 = t+1+g by omega] at this
/-- maximum over a finite set -/
theorem maxN (A : Nat → Nat → Prop) (hA : ∀ i N N', N ≤ N' → A i N → A i N') (B : Nat) (h : ∀ i, i < B → ∃ N, A i N) :
    ∃ N, ∀ i, i < B → A i N := by
  induction B with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ B ih =>
    obtain ⟨N1, h1⟩ := ih (fun i hi => h i (by omega)); obtain ⟨N2, h2⟩ := h B (by omega)
    refine ⟨N1+N2, fun i hi => ?_⟩
    by_cases e : i = B
    · subst e; exact hA _ _ _ (by omega) h2
    · exact hA _ _ _ (by omega) (h1 i (by omega))
theorem maxG (A : G → Nat → Prop) (hA : ∀ c N N', N ≤ N' → A c N → A c N') (B : Nat) (h : ∀ c, ∃ N, A c N) :
    ∃ N, ∀ c : G, c.re.natAbs < B → c.im.natAbs < B → A c N := by
  have key : ∀ e f : Int, ∃ N, ∀ i, i < B → ∀ j, j < B → A ⟨e*(i:Int), f*(j:Int)⟩ N := by
    intro e f
    refine maxN (fun i N => ∀ j, j < B → A ⟨e*(i:Int), f*(j:Int)⟩ N) (fun i N N' h1 h2 j hj => hA _ _ _ h1 (h2 j hj)) B (fun i _ => ?_)
    exact maxN (fun j N => A ⟨e*(i:Int), f*(j:Int)⟩ N) (fun _ _ _ h1 h2 => hA _ _ _ h1 h2) B (fun j _ => h _)
  obtain ⟨N1, h1⟩ := key 1 1; obtain ⟨N2, h2⟩ := key 1 (-1); obtain ⟨N3, h3⟩ := key (-1) 1; obtain ⟨N4, h4⟩ := key (-1) (-1)
  refine ⟨N1+N2+N3+N4, fun c hr hi => ?_⟩
  have a1 := h1 _ hr _ hi; have a2 := h2 _ hr _ hi; have a3 := h3 _ hr _ hi; have a4 := h4 _ hr _ hi
  rcases Int.natAbs_eq c.re with e1 | e1 <;> rcases Int.natAbs_eq c.im with e2 | e2
  · rw [show c = ⟨1*(c.re.natAbs:Int), 1*(c.im.natAbs:Int)⟩ by ext <;> simp only <;> omega]; exact hA _ _ _ (by omega) a1
  · rw [show c = ⟨1*(c.re.natAbs:Int), -1*(c.im.natAbs:Int)⟩ by ext <;> simp only <;> omega]; exact hA _ _ _ (by omega) a2
  · rw [show c = ⟨-1*(c.re.natAbs:Int), 1*(c.im.natAbs:Int)⟩ by ext <;> simp only <;> omega]; exact hA _ _ _ (by omega) a3
  · rw [show c = ⟨-1*(c.re.natAbs:Int), -1*(c.im.natAbs:Int)⟩ by ext <;> simp only <;> omega]; exact hA _ _ _ (by omega) a4
/-- at level 0, gap c: absorbing word within N -/
def As (c : G) (N : Nat) : Prop := ∃ K, K ≤ N ∧ ∃ r' : G, ∃ n, n ≤ N ∧ ∀ t : G,
  Vn n (r' + p^K*t) = Vn n (r' + p^K*t + c) ∧ od n (r' + p^K*t) = od n (r' + p^K*t + c)
theorem sqI (a : Int) : 0 ≤ a*a := by rw [← Int.natAbs_mul_self' a]; exact_mod_cast Nat.zero_le _
theorem us_nat : ∃ T : Nat, Fz.us = (T:Rat) := ⟨3000000, by unfold Fz.us; simp⟩
theorem As_ex (B : Nat) : ∃ N, ∀ c : G, nn c < B → As c N := by
  obtain ⟨N, hN⟩ := maxG As (by
    rintro c N N' h ⟨K, h1, r', n, h2, h3⟩; exact ⟨K, by omega, r', n, by omega, h3⟩) B (by
    intro c
    obtain ⟨K, r', _, _, n, h⟩ := theorem7b_dense 0 c 0 0
    refine ⟨K+n, K, by omega, r', n, by omega, fun t => ?_⟩
    have := h t
    rw [show (3:G)^0*(r' + p^K*t) = r' + p^K*t by grind] at this
    exact ⟨this.1, by omega⟩)
  refine ⟨N, fun c h => hN c ?_ ?_⟩
  all_goals
    have h1 := nn_cast c; unfold nsq at h1
    have h2 : (nn c : Int) < B := by exact_mod_cast h
    have a := sqI c.re; have b := sqI c.im
  · have : (c.re.natAbs:Int) ≤ c.re*c.re := by rw [← Int.natAbs_mul_self' c.re]; exact_mod_cast Nat.le_mul_self _
    omega
  · have : (c.im.natAbs:Int) ≤ c.im*c.im := by rw [← Int.natAbs_mul_self' c.im]; exact_mod_cast Nat.le_mul_self _
    omega
theorem good_arr (d : G) : ∃ g K, ∀ s : Nat × G, B0 d s → Tree.Arr f0 f1 (Fg d g) K s := by
  obtain ⟨T, hT⟩ := us_nat
  obtain ⟨N, hN⟩ := As_ex (T*T+1)
  refine ⟨N, N, ?_⟩
  rintro ⟨t, z⟩ ⟨h, h', hm, hP⟩
  simp only at h h' hm hP
  have p1 := orb_P 0 0 (by grind) z t; have p2 := orb_P d _ (Q0 d) z t
  have g1 := orb_Gr 0 0 (by grind) P00 z t; have g2 := orb_Gr d _ (Q0 d) (Qd d) z t
  obtain ⟨t1, m1, P1, A1, p0, p1', p2', p3⟩ := g1
  obtain ⟨t2, m2, P2, A2, q0, q1, q2, q3⟩ := g2
  obtain ⟨_, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    rcases p3 with h1 | h1 | h1
    · exact h1
    · omega
    · omega
  obtain ⟨_, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    rcases q3 with h1 | h1 | h1
    · exact h1
    · omega
    · omega
  have true_value : ∀ (a : G) (P : Rat) (ζ : G) (v : G) (m : Nat) (P' : Rat), orb a P ζ t = ⟨v,0,m,P'⟩ → Vn t (ζ+a) = v ∧ od t (ζ+a) = m := by
    intro a P ζ v m P' ho
    obtain ⟨t', m', h1, h2, h3⟩ := orb_V a P ζ t
    rw [ho] at h1 h3
    rcases h3 with ⟨_, rfl, rfl⟩ | h3 | h3
    · exact ⟨h1, h2⟩
    · simp at h3
    · simp at h3
  have fA := fun s => orb_free h s; have fB := fun s => orb_free h' s
  generalize hx : (orb 0 0 z t).v = x at *; generalize hy : (orb d (nn d) z t).v = y at *
  have hc : nn (y - x) < T*T+1 := by
    have e : p^t*(y - x) = A2 + (-1)*A1 := by
      have : p^t*(y - x) = p^t*y - p^t*x := by grind
      rw [this, p1', q1, hm]; grind
    have hw := w2_pos t
    have b1 : LeW (w2 t) ((-1)*A1) (orb 0 0 z t).P := by
      unfold LeW at *; rw [nsqR_mul, show nsq (-1) = 1 by decide]; grind
    have b2 := LeW.add (Rat.le_of_lt hw) q0 p0 q2 b1
    rw [← e] at b2
    unfold LeW at b2; rw [nsqR_mul, nsq_pn] at b2
    have b3 := Rat.le_of_mul_le_mul_left b2 hw
    have b4 : (orb d (nn d) z t).P + (orb 0 0 z t).P ≤ (T:Rat) := by rw [← hT]; grind
    have k1 := Rat.mul_le_mul_of_nonneg_left b4 (show 0 ≤ (orb d (nn d) z t).P + (orb 0 0 z t).P by grind)
    have b6 : ((nsq (y - x):Int):Rat) ≤ ((T*T:Nat):Rat) := by
      rw [Rat.natCast_mul]
      have k2 := Rat.mul_le_mul_of_nonneg_right b4 (show 0 ≤ (T:Rat) by grind)
      grind
    rw [← nn_cast] at b6
    have b7 : nn (y - x) ≤ T*T := by exact_mod_cast b6
    omega
  obtain ⟨K, hK, r', n, hn, hF⟩ := hN _ hc
  obtain ⟨i, s0, hi⟩ := inv3q (orb 0 0 z t).m K
  refine Tree.Arr_mono (Fg_ass d N) hK _ (arrives_g d N K t z (i*(r' - x)) (fun s => ?_))
  have v1 := true_value _ _ _ _ _ _ (fA (i*(r' - x) + p^K*s)); have v2 := true_value _ _ _ _ _ _ (fB (i*(r' - x) + p^K*s))
  have e1 : x + 3^(orb 0 0 z t).m*(i*(r' - x) + p^K*s) = r' + p^K*(s0*(r'-x) + 3^(orb 0 0 z t).m*s) := by
    have : x + 3^(orb 0 0 z t).m*(i*(r' - x) + p^K*s) = x + (3^(orb 0 0 z t).m*i)*(r'-x) + p^K*(3^(orb 0 0 z t).m*s) := by grind
    rw [this, hi]; grind
  have e2 : y + 3^(orb d (nn d) z t).m*(i*(r' - x) + p^K*s) = (x + 3^(orb 0 0 z t).m*(i*(r' - x) + p^K*s)) + (y - x) := by rw [← hm]; grind
  rw [e2, e1] at v2; rw [e1] at v1
  obtain ⟨n1, n2⟩ := hF (s0*(r'-x) + 3^(orb 0 0 z t).m*s)
  have : FuV (t+n) 0 d (z + p^t*(i*(r' - x) + p^K*s)) := by
    refine ⟨?_, ?_⟩
    · rw [Vn_add, Vn_add, v1.1, v2.1, n1]
    · rw [od_add, od_add, v1.1, v2.1, v1.2, v2.2, n2, hm]
  have := FuV_add this (N-n)
  rwa [show t+n+(N-n) = t+N by omega] at this
end G

namespace G
open Classical
/-! ### Bounds on V after a fixed number of steps -/
def Lim (L : Nat) (o o' : Orb) : Prop := 0 ≤ o.P ∧ 0 ≤ o'.P ∧ o.P ≤ (L:Rat) ∧ o'.P ≤ (L:Rat) ∧ lv o.m o'.m ≤ L
theorem stp_P (o : Orb) (h : 0 ≤ o.P) : 0 ≤ (stp o).P ∧ (stp o).P ≤ 3*o.P+1 ∧ o.m ≤ (stp o).m ∧ (stp o).m ≤ o.m+1 := by
  unfold stp κ; (repeat' split) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> first | omega | grind
theorem Lim.stp {L : Nat} {o o' : Orb} (h : Lim L o o') : Lim (3*L+1) (stp o) (stp o') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have a := stp_P o h1; have b := stp_P o' h2
  have e : ((3*L+1:Nat):Rat) = 3*(L:Rat)+1 := by grind
  refine ⟨a.1, b.1, by rw [e]; grind, by rw [e]; grind, ?_⟩
  unfold lv at *; omega
def LimN (d : G) (L : Nat) (s : Nat × G) : Prop := Lim L (orb 0 0 s.2 s.1) (orb d (nn d) s.2 s.1)
theorem LimN.rotate {d : G} {L t : Nat} {z : G} (h : LimN d L (t, z)) (x : G) : LimN d L (t, z + p^t*x) := by
  unfold LimN Lim at *; simp only at *
  have a := orb_rmP 0 0 z t x; have b := orb_rmP d (nn d) z t x
  rw [a.2.1, a.2.2, b.2.1, b.2.2]; exact h
theorem LimN.f0 {d : G} {L t : Nat} {z : G} (h : LimN d L (t, z)) : LimN d (3*L+1) (t+1, z) := Lim.stp h
theorem LimN.f1 {d : G} {L t : Nat} {z : G} (h : LimN d L (t, z)) : LimN d (3*L+1) (t+1, z+p^t) := by
  have := LimN.f0 (h.rotate 1); rwa [show z + p^t*1 = z + p^t by grind] at this
theorem W0_su {L : Nat} {o o' : Orb} (h : Lim L o o') : W0 o o' ≤ 20*(L:Rat) + 8000000 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hL : (0:Rat) ≤ (L:Rat) := by exact_mod_cast Nat.zero_le _
  have nR1 : ∀ n, Fz.nR n ≤ (n:Rat) := by
    intro n; unfold Fz.nR; have := Fz.R_pos n
    have := Rat.mul_le_mul_of_nonneg_left this.2 (show (0:Rat) ≤ (n:Rat) by exact_mod_cast Nat.zero_le n); grind
  have g1 : ∀ n, Fz.gg n ≤ (n:Rat) + 3400000 := by
    intro n; unfold Fz.gg; have := Fz.R_pos n; have := Fz.nR_nn n; grind
  have ca : ∀ n, n ≤ L+1 → (n:Rat) ≤ (L:Rat)+1 := by
    intro n hn; have : ((n:Nat):Rat) ≤ ((L+1:Nat):Rat) := by exact_mod_cast hn
    rw [Rat.natCast_add] at this; exact this
  have l0 := ca _ (show lv o.m o'.m ≤ L+1 by omega)
  have l1 := ca _ (show lv (o.m+1) o'.m ≤ L+1 by unfold lv at *; omega)
  have l2 := ca _ (show lv o.m (o'.m+1) ≤ L+1 by unfold lv at *; omega)
  have m1 := ca _ (show min (lv o.m o'.m) (lv (o.m+1) o'.m) ≤ L+1 by unfold lv at *; omega)
  have m2 := ca _ (show min (lv o.m o'.m) (lv o.m (o'.m+1)) ≤ L+1 by unfold lv at *; omega)
  have F : ∀ a b : Nat, (a:Rat) ≤ (L:Rat)+1 → (b:Rat) ≤ (L:Rat)+1 → ((min a b:Nat):Rat) ≤ (L:Rat)+1 →
      Fz.F1 a b + Fz.N (min a b) ≤ 3*(L:Rat) + 3500000 ∧ Fz.F1 a b ≤ 3*(L:Rat) + 3500000 ∧ Fz.F2 a b ≤ 3*(L:Rat) + 3500000 := by
    intro a b ha hb hm
    have := g1 a; have := g1 b; have := nR1 (min a b); have := Fz.R_pos (min a b)
    unfold Fz.F1 Fz.F2 Fz.E Fz.N; grind
  have F1 := F _ _ l0 l1 m1; have F2 := F _ _ l0 l2 m2
  have c := clk_le o o'; have := nR1 (lv o.m o'.m); have r := Fz.R_pos (lv o.m o'.m); have := g1 (lv o.m o'.m)
  have wn : ∀ r, 0 ≤ wt r ∧ wt r ≤ 1 := by intro r; unfold wt; (repeat' split) <;> grind
  have k1 := Rat.mul_le_mul_of_nonneg_right (wn o.r).2 h1; have k2 := Rat.mul_le_mul_of_nonneg_right (wn o'.r).2 h2
  have k3 := Rat.mul_nonneg (wn o.r).1 h1; have k4 := Rat.mul_nonneg (wn o'.r).1 h2
  have k5 := Rat.mul_le_mul_of_nonneg_left r.2 (show 0 ≤ wt o.r*o.P + wt o'.r*o'.P by grind)
  unfold W0
  generalize (wt o.r*o.P + wt o'.r*o'.P) * Fz.R (lv o.m o'.m) = A at *
  repeat' split
  all_goals grind
theorem U0_su (M : Nat) {L : Nat} {o o' : Orb} (h : Lim L o o') : U0 M o o' ≤ 20*(L:Rat) + 100 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hL : (0:Rat) ≤ (L:Rat) := by exact_mod_cast Nat.zero_le _
  have ca : ∀ n, n ≤ L+1 → ((ww n:Nat):Rat) ≤ 4*(L:Rat)+12 := by
    intro n hn; have : ((ww n:Nat):Rat) ≤ ((4*L+12:Nat):Rat) := by exact_mod_cast (Nat.le_trans (ww_le n) (by omega))
    rw [Rat.natCast_add, Rat.natCast_mul] at this; exact this
  have l0 := ca _ (show lv o.m o'.m ≤ L+1 by omega)
  have l1 := ca _ (show lv (o.m+1) o'.m ≤ L+1 by unfold lv at *; omega)
  have l2 := ca _ (show lv o.m (o'.m+1) ≤ L+1 by unfold lv at *; omega)
  have u := fun n => (uu_ge M n).2
  have u0 := u (lv o.m o'.m); have u1 := u (lv (o.m+1) o'.m); have u2 := u (lv o.m (o'.m+1))
  have c := (clu_bd o o').2
  unfold U0 G1 G2 ee
  repeat' split
  all_goals grind
def pas (L : Nat) : Nat := 3*(3*L+1)+1
theorem V1_su (M : Nat) (hM : 1 ≤ M) (d : G) (L : Nat) (s : Nat × G) (h : LimN d L s) :
    V1 M d s ≤ (M:Rat)*((154*(20*pas L + 8000000) + (20*pas L + 102):Nat):Rat) := by
  obtain ⟨t, z⟩ := s
  have hM' : (1:Rat) ≤ (M:Rat) := by exact_mod_cast hM
  have mono : ∀ {L L' : Nat} {o o' : Orb}, L ≤ L' → Lim L o o' → Lim L' o o' := by
    intro L L' o o' h ⟨h1, h2, h3, h4, h5⟩
    have : (L:Rat) ≤ (L':Rat) := by exact_mod_cast h
    exact ⟨h1, h2, by grind, by grind, by omega⟩
  have key : ∀ t z, LimN d (pas L) (t, z) → W0 (orb 0 0 z t) (orb d (nn d) z t) ≤ 20*((pas L:Nat):Rat) + 8000000 ∧
      U0 M (orb 0 0 z t) (orb d (nn d) z t) ≤ 20*((pas L:Nat):Rat) + 100 := fun t z h => ⟨W0_su h, U0_su M h⟩
  have a0 := key t z (mono (by unfold pas; omega) h)
  have b0 := key (t+1) z (mono (by unfold pas; omega) h.f0)
  have b1 := key (t+1) (z+p^t) (mono (by unfold pas; omega) h.f1)
  have c0 := key (t+2) z h.f0.f0
  have c1 := key (t+2) (z+p^(t+1)) h.f0.f1
  have c2 := key (t+2) (z+p^t) h.f1.f0
  have c3 := key (t+2) (z+p^t+p^(t+1)) h.f1.f1
  have w : Wd d (t,z) ≤ 20*((pas L:Nat):Rat) + 8000000 := by
    unfold Wd W; (repeat' split) <;> simp only <;> grind
  have u : Ud M d (t,z) ≤ 20*((pas L:Nat):Rat) + 102 := by
    unfold Ud U; (repeat' split) <;> simp only <;> grind
  have w' := Rat.mul_le_mul_of_nonneg_left w (show 0 ≤ 154*(M:Rat) by grind)
  have hp : (0:Rat) ≤ ((pas L:Nat):Rat) := by exact_mod_cast Nat.zero_le _
  have u' := Rat.mul_le_mul_of_nonneg_right hM' (show 0 ≤ 20*((pas L:Nat):Rat) + 102 by grind)
  have e : ((154*(20*pas L + 8000000) + (20*pas L + 102):Nat):Rat) = 154*(20*((pas L:Nat):Rat) + 8000000) + (20*((pas L:Nat):Rat) + 102) := by
    simp only [Rat.natCast_add, Rat.natCast_mul]; rfl
  unfold V1; rw [e]; generalize ((pas L:Nat):Rat) = q at *; grind
def it : Nat → Nat → Nat
  | 0, L => L
  | k+1, L => it k (3*L+1)
theorem V1_dis (M : Nat) (hM : 1 ≤ M) (d : G) (K L : Nat) (s : Nat × G) (h : LimN d L s) :
    Tree.Descends f0 f1 (V1 M d) ((M:Rat)*((154*(20*pas (it K L) + 8000000) + (20*pas (it K L) + 102):Nat):Rat)) K s := by
  induction K generalizing L s with
  | zero => exact V1_su M hM d L s h
  | succ K ih => exact ⟨ih _ _ h.f0, ih _ _ h.f1⟩
theorem h_w2 (K : Nat) : Tree.h K * w2 K = 1 := by
  induction K with
  | zero => simp only [Tree.h, w2]; grind
  | succ K ih => simp only [Tree.h, w2]; grind

/-- unmerged proportion after M² digits: at most C/M -/
theorem proportion_rate (d : G) : ∃ g : Nat, ∃ C : Rat, 0 ≤ C ∧ ∀ M : Nat, 1 ≤ M →
    Tree.q f0 f1 (Fg d g) (M*M) (0,0) * (M:Rat) ≤ C := by
  obtain ⟨g, K, hK⟩ := good_arr d
  obtain ⟨T, hT⟩ := us_nat
  generalize hC : 154*(20*pas (it K T) + 8000000) + (20*pas (it K T) + 102) = C0
  have w := Wd_nn d (0,0); have hw := w2_pos K
  have hC0 : (0:Rat) ≤ (C0:Rat) := by exact_mod_cast Nat.zero_le _
  have hK0 : (0:Rat) ≤ (K:Rat) := by exact_mod_cast Nat.zero_le _
  have k1 := Rat.mul_nonneg (show 0 ≤ (C0:Rat)+(K:Rat) by grind) (Rat.le_of_lt hw)
  refine ⟨g, 154*Wd d (0,0) + ((C0:Rat)+(K:Rat))*w2 K, by grind, fun M hM => ?_⟩
  have hM' : (1:Rat) ≤ (M:Rat) := by exact_mod_cast hM
  have hMC := Rat.mul_nonneg (show 0 ≤ (M:Rat) by grind) hC0
  have hh := Tree.h_pos K; have hhw := h_w2 K
  have w1 : 1 ≤ w2 K := by
    have := Rat.mul_le_mul_of_nonneg_right hh.2 (Rat.le_of_lt hw); grind
  have main := Tree.fast_bound (f := f0) (g := f1) (Fu := Fg d g) (Go := B0 d) (V1 M d) (V1_nn M d) (Fg_ass d g) (M*M) K
    ((M:Rat)*(C0:Rat)) (((M:Rat)*(C0:Rat)+(K:Rat))*w2 K) hMC
    (by have := Rat.mul_le_mul_of_nonneg_left w1 (show 0 ≤ (M:Rat)*(C0:Rat)+(K:Rat) by grind); grind)
    (by have : Tree.h K * (((M:Rat)*(C0:Rat)+(K:Rat))*w2 K) = ((M:Rat)*(C0:Rat)+(K:Rat))*(Tree.h K * w2 K) := by grind
        rw [this, hhw]
        have := Rat.mul_nonneg (Rat.le_of_lt hh.1) (show 0 ≤ (M:Rat)*(C0:Rat)+(K:Rat) by grind); grind)
    (fun s hs => ⟨hK s hs, by
      have := V1_dis M hM d K T s (by
        obtain ⟨_, _, h3, h4⟩ := hs
        have p1 := orb_P 0 0 (by grind) s.2 s.1; have p2 := orb_P d _ (Q0 d) s.2 s.1
        rw [hT] at h4
        exact ⟨p1, p2, by grind, by grind, by unfold lv; omega⟩)
      rwa [hC] at this⟩)
    (fun s _ hs => V_sup M hM (by grind) (Q0 d) hs)
    (M*M) (Nat.le_refl _) (0,0)
  have u0 : Ud M d (0,0) = 0 := by
    unfold Ud; rw [U_free M (.inl rfl)]; simp only [orb]; rw [U0_free, clu_0]; simp [lv, uu]; try grind
  unfold V1 at main; rw [u0, Rat.natCast_mul] at main
  have k2 := Rat.mul_nonneg hK0 (Rat.le_of_lt hw)
  have k3 := Rat.mul_le_mul_of_nonneg_right hM' k2
  refine Rat.le_of_mul_le_mul_right (c := (M:Rat)) ?_ (by grind)
  grind

theorem qD_gap (d : G) (g n : Nat) (s : Nat × G) : Tree.q f0 f1 (FuD d) (n+(g+3)) s ≤ Tree.q f0 f1 (Fg d g) n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : Fg d g s
    · rw [Nat.zero_add, qD_zero d (s.1+g) (g+3) s (by omega) h]; exact (Tree.q_le 0 s).1
    · have := (Tree.q_le (f := f0) (g := f1) (Fu := FuD d) (0+(g+3)) s).2; simp only [Tree.q, h, if_false]; exact this
  | succ n ih =>
    have := ih (f0 s); have := ih (f1 s)
    rw [show n+1+(g+3) = n+(g+3)+1 by omega]; rw [Tree.q, Tree.q]; grind
theorem q_decreasing (d : G) (g n j : Nat) (s : Nat × G) : Tree.q f0 f1 (Fg d g) (n+j) s ≤ Tree.q f0 f1 (Fg d g) n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : Fg d g s
    · rw [Tree.q_fu (Fg_ass d g) _ s h]; exact (Tree.q_le 0 s).1
    · have := (Tree.q_le (f := f0) (g := f1) (Fu := Fg d g) (0+j) s).2; simp only [Tree.q, h, if_false]; exact this
  | succ n ih =>
    have := ih (f0 s); have := ih (f1 s)
    rw [show n+1+j = n+j+1 by omega]; rw [Tree.q, Tree.q]; grind
theorem int_sqrt (n : Nat) : ∃ M, M*M ≤ n ∧ n < (M+1)*(M+1) := by
  induction n with
  | zero => exact ⟨0, by omega, by omega⟩
  | succ n ih =>
    obtain ⟨M, h1, h2⟩ := ih
    by_cases h : n+1 < (M+1)*(M+1)
    · exact ⟨M, by omega, h⟩
    · exact ⟨M+1, by omega, by grind⟩

/-- **Theorem 12, upper bound** (Theorem 6.2 of the paper). For every d there is a constant C such that for every k
    (1 - f_k(d))² ≤ C/k, that is 1 - f_k(d) ≤ √C/√k. -/
theorem theorem12 (d : G) : ∃ C : Nat, ∀ k, k*((2^k - decided d k)*(2^k - decided d k)) ≤ C*(2^k*2^k) := by
  obtain ⟨g, C1, hC1, H⟩ := proportion_rate d
  obtain ⟨C2, hC2⟩ := natR (C1*C1)
  refine ⟨C2*(g+7) + (g+4), fun k => ?_⟩
  have hle := decided_le d k
  have hy : 2^k - decided d k ≤ 2^k := Nat.sub_le _ _
  have hyy := Nat.mul_le_mul hy hy
  by_cases hk : k < g+4
  · refine Nat.le_trans (Nat.mul_le_mul (show k ≤ g+4 by omega) hyy) (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨n, rfl⟩ : ∃ n, k = n+(g+3) := ⟨k-(g+3), by omega⟩
    obtain ⟨M, h1, h2⟩ := int_sqrt n
    have hM : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · subst h; omega
      · exact h
    obtain ⟨j, rfl⟩ : ∃ j, n = M*M+j := ⟨n-M*M, by omega⟩
    have a := H M hM
    have b := Rat.le_trans (qD_gap d g (M*M+j) (0,0)) (q_decreasing d g (M*M) j (0,0))
    have hk2 : M*M+j+(g+3) ≤ M*M*(g+7) := by
      have : M ≤ M*M := Nat.le_mul_of_pos_left _ hM
      have : 1*(g+3) ≤ M*M*(g+3) := Nat.mul_le_mul_right _ (Nat.mul_pos hM hM)
      have : M*M*(g+7) = M*M*(g+3) + 4*(M*M) := by grind
      have : (M+1)*(M+1) = M*M+2*M+1 := by grind
      omega
    generalize M*M+j+(g+3) = k at *
    have c := qD_count d k 0 0
    rw [Nat.zero_add] at c
    have hw := w2_pos k; have hw2 := w2_cast k
    have h4 : ((2^k - decided d k : Nat):Rat) = Tree.q f0 f1 (FuD d) k (0,0) * w2 k := by
      have : ((2^k - decided d k + decided d k : Nat):Rat) = ((2^k:Nat):Rat) := by rw [Nat.sub_add_cancel hle]
      rw [Rat.natCast_add] at this; rw [c]; show _ = w2 k - ((decided d k:Nat):Rat); rw [hw2]; grind
    have hM0 : (0:Rat) ≤ (M:Rat) := by exact_mod_cast Nat.zero_le _
    have q0 := (Tree.q_le (f := f0) (g := f1) (Fu := FuD d) k (0,0)).1
    generalize Tree.q f0 f1 (FuD d) k (0,0) = x at *
    have a1 : x*(M:Rat) ≤ C1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right b hM0) a
    have a2 : 0 ≤ x*(M:Rat) := Rat.mul_nonneg q0 hM0
    have a3 := Rat.mul_le_mul_of_nonneg_left a1 a2
    have a4 := Rat.mul_le_mul_of_nonneg_right a1 hC1
    have a5 : (x*(M:Rat))*(x*(M:Rat)) ≤ (C2:Rat) := by grind
    generalize 2^k - decided d k = y at *
    have a6 : ((M*M*(y*y) : Nat):Rat) ≤ ((C2*(2^k*2^k):Nat):Rat) := by
      simp only [Rat.natCast_mul]; rw [h4, ← hw2]
      have := Rat.mul_le_mul_of_nonneg_right a5 (Rat.mul_nonneg (Rat.le_of_lt hw) (Rat.le_of_lt hw)); grind
    have a7 : M*M*(y*y) ≤ C2*(2^k*2^k) := by exact_mod_cast a6
    have b1 := Nat.mul_le_mul_right (y*y) hk2
    have b2 := Nat.mul_le_mul_right (g+7) a7
    generalize 2^k*2^k = X at *
    have b3 : M*M*(g+7)*(y*y) = M*M*(y*y)*(g+7) := by grind
    have b4 : (C2*(g+7)+(g+4))*X = C2*X*(g+7) + (g+4)*X := by grind
    omega
end G
#print axioms G.theorem12

/-! ### Final statements, read again: if they changed, these lines would not compile -/
example : ∀ d : G, ∃ C : Nat, ∀ k, k*((2^k - G.decided d k)*(2^k - G.decided d k)) ≤ C*(2^k*2^k) := G.theorem12
example : ∀ d : G, d ≠ 0 → ∀ k, 1 ≤ k → 2^k*2^k ≤ 4*((k+2)/3)*((2^k - G.decided d k)*(2^k - G.decided d k)) := G.theorem11_sqrt

/-! ### The constant: active times (Proposition 14) -/
namespace G
open Classical
/-- active node: both points free, different parities -/
def Att (d : G) (s : Nat × G) : Prop :=
  (orb 0 0 s.2 s.1).r = 0 ∧ (orb d 0 s.2 s.1).r = 0 ∧ ¬ (Even (orb 0 0 s.2 s.1).v ↔ Even (orb d 0 s.2 s.1).v)
/-- active node at level 0 -/
def Att0 (d : G) (s : Nat × G) : Prop := Att d s ∧ (orb 0 0 s.2 s.1).m = (orb d 0 s.2 s.1).m
/-- proportion of the paths that meet at least j active times in the next n digits -/
noncomputable def act (d : G) : Nat → Nat → Nat × G → Rat
  | 0, _, _ => 1
  | _+1, 0, _ => 0
  | j+1, n+1, s => if Att d s then (act d j n (f0 s) + act d j n (f1 s))/2 else (act d (j+1) n (f0 s) + act d (j+1) n (f1 s))/2
/-- mean number of active times at level 0 in the next n digits -/
noncomputable def zz (d : G) : Nat → Nat × G → Rat
  | 0, _ => 0
  | n+1, s => (if Att0 d s then 1 else 0) + (zz d n (f0 s) + zz d n (f1 s))/2
/-- probability that the level walk makes J more jumps without touching 0 -/
def X0 (J : Nat) (o o' : Orb) : Rat :=
  if o.r = o'.r then Sv J (lv o.m o'.m)
  else if o.r = 0 then
    (if o'.r = 1 then 3/4*Sv J (lv o.m o'.m) + 1/4*Sv J (lv (o.m+1) o'.m) else 1/2*Sv J (lv o.m o'.m) + 1/2*Sv J (lv (o.m+1) o'.m))
  else if o'.r = 0 then
    (if o.r = 1 then 3/4*Sv J (lv o.m o'.m) + 1/4*Sv J (lv o.m (o'.m+1)) else 1/2*Sv J (lv o.m o'.m) + 1/2*Sv J (lv o.m (o'.m+1)))
  else if o.r = 1 then 3/4*Sv J (lv o.m o'.m) + 1/4*Sv J (lv (o.m+1) o'.m)
  else 3/4*Sv J (lv o.m o'.m) + 1/4*Sv J (lv o.m (o'.m+1))
theorem X0_sym (J : Nat) (o o' : Orb) (h : o.r ≤ 2) (h' : o'.r ≤ 2) : X0 J o o' = X0 J o' o := by
  obtain ⟨v, r, m, P⟩ := o; obtain ⟨v', r', m', P'⟩ := o'
  unfold X0; simp only at *
  rw [lv_sym m m', lv_sym (m+1) m', lv_sym m (m'+1)]
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have : r' = 0 ∨ r' = 1 ∨ r' = 2 := by omega
  rcases ‹r = 0 ∨ r = 1 ∨ r = 2› with rfl | rfl | rfl <;> rcases ‹r' = 0 ∨ r' = 1 ∨ r' = 2› with rfl | rfl | rfl <;> simp
theorem X0_bd (J : Nat) (o o' : Orb) : 0 ≤ X0 J o o' ∧ X0 J o o' ≤ 1 := by
  have a := fun k => Sv_bd J k
  unfold X0; (repeat' split) <;> grind
section
variable {a b : G} {P Q : Rat} {t : Nat} {z : G} (J : Nat)
theorem X20 (h : (orb a P z t).r = 2) (h' : (orb b Q z t).r = 0) :
    X0 J (orb a P z (t+1)) (orb b Q z (t+1)) + X0 J (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) = 2*X0 J (orb a P z t) (orb b Q z t) := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h' 1; have g := orb_rmP a P z t 1
  rw [← e] at f g
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  by_cases hv : Even (orb b Q z t).v
  · have nv : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl.1 k hv
    simp [X0, orb, stp, h, h', f, g, hv, nv, lv_ss]; grind
  · have nv := fl.2 hv
    simp [X0, orb, stp, h, h', f, g, hv, nv, lv_ss]; grind
theorem X10 (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 0) :
    X0 J (orb a P z (t+1)) (orb b Q z (t+1)) + X0 J (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) = 2*X0 J (orb a P z t) (orb b Q z t) := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h' 1; have g := orb_rmP a P z t 1
  rw [← e] at f g
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  by_cases hv : Even (orb b Q z t).v
  · have nv : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl.1 k hv
    simp [X0, orb, stp, h, h', f, g, hv, nv, lv_ss]; grind
  · have nv := fl.2 hv
    simp [X0, orb, stp, h, h', f, g, hv, nv, lv_ss]; grind
theorem X12 (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 2) :
    X0 J (orb a P z (t+1)) (orb b Q z (t+1)) + X0 J (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) = 2*X0 J (orb a P z t) (orb b Q z t) := by
  have e : z + p^t = z + p^t*1 := by grind
  have g := orb_rmP a P z t 1; have g' := orb_rmP b Q z t 1
  rw [← e] at g g'
  simp [X0, orb, stp, h, h', g, g']; grind
theorem XU (h : (orb a P z t).r ≠ 0) (h' : (orb b Q z t).r = (orb a P z t).r) :
    X0 J (orb a P z (t+1)) (orb b Q z (t+1)) + X0 J (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) = 2*X0 J (orb a P z t) (orb b Q z t) := by
  have e : z + p^t = z + p^t*1 := by grind
  have g := orb_rmP a P z t 1; have g' := orb_rmP b Q z t 1
  rw [← e] at g g'
  have r2 := orb_r2 a P z t
  have c : (orb a P z t).r = 1 ∨ (orb a P z t).r = 2 := by omega
  rcases c with c | c <;> simp [X0, orb, stp, h', c, g, g'] <;> grind
/-- both free, same parity -/
theorem X00 (h : (orb a P z t).r = 0) (h' : (orb b Q z t).r = 0) (hp : Even (orb a P z t).v ↔ Even (orb b Q z t).v) :
    X0 J (orb a P z (t+1)) (orb b Q z (t+1)) + X0 J (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) = 2*X0 J (orb a P z t) (orb b Q z t) := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h 1; have f' := orb_free h' 1
  rw [← e] at f f'
  have fl := flip (v := (orb a P z t).v) (orb a P z t).m
  have fl' := flip (v := (orb b Q z t).v) (orb b Q z t).m
  by_cases hv : Even (orb a P z t).v
  · have hv' := hp.1 hv
    have nv : ¬ Even ((orb a P z t).v + 3^(orb a P z t).m*1) := fun k => fl.1 k hv
    have nv' : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl'.1 k hv'
    simp [X0, orb, stp, h, h', f, f', hv, hv', nv, nv', lv_ss]; grind
  · have hv' : ¬ Even (orb b Q z t).v := fun k => hv (hp.2 k)
    have nv := fl.2 hv; have nv' := fl'.2 hv'
    simp [X0, orb, stp, h, h', f, f', hv, hv', nv, nv', lv_ss]; grind
/-- active time -/
theorem XA (h : (orb a P z t).r = 0) (h' : (orb b Q z t).r = 0) (hp : ¬ (Even (orb a P z t).v ↔ Even (orb b Q z t).v)) :
    X0 J (orb a P z (t+1)) (orb b Q z (t+1)) + X0 J (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) =
     (if (orb a P z t).m = (orb b Q z t).m then 2*h0 (J+1) else 2*X0 (J+1) (orb a P z t) (orb b Q z t)) := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h 1; have f' := orb_free h' 1
  rw [← e] at f f'
  have fl := flip (v := (orb a P z t).v) (orb a P z t).m
  have fl' := flip (v := (orb b Q z t).v) (orb b Q z t).m
  have key : ∀ m m', 1/2*Sv J (lv (m+1) m') + 1/2*Sv J (lv m m') + (1/2*Sv J (lv m (m'+1)) + 1/2*Sv J (lv m m')) =
      if m = m' then 2*h0 (J+1) else 2*Sv (J+1) (lv m m') := by
    intro m m'
    by_cases k : m = m'
    · subst k
      rw [if_pos rfl, show lv (m+1) m = 1 by unfold lv; omega, show lv m (m+1) = 1 by unfold lv; omega, show lv m m = 0 by unfold lv; omega, Sv_0]
      simp only [h0]; grind
    · rw [if_neg k]
      have : ∃ i, lv m m' = i+1 ∧ (lv (m+1) m' = i ∧ lv m (m'+1) = i+2 ∨ lv (m+1) m' = i+2 ∧ lv m (m'+1) = i) :=
        ⟨lv m m' - 1, by unfold lv; omega⟩
      obtain ⟨i, c1, ⟨c2, c3⟩ | ⟨c2, c3⟩⟩ := this <;> rw [c1, c2, c3] <;> simp only [Sv] <;> grind
  have k := key (orb a P z t).m (orb b Q z t).m
  by_cases hv : Even (orb a P z t).v
  · have hv' : ¬ Even (orb b Q z t).v := fun k => hp (by simp [hv, k])
    have nv : ¬ Even ((orb a P z t).v + 3^(orb a P z t).m*1) := fun k => fl.1 k hv
    have nv' := fl'.2 hv'
    simp [X0, orb, stp, h, h', f, f', hv, hv', nv, nv', lv_ss]; rw [← k]; try grind
  · have hv' : Even (orb b Q z t).v := by false_or_by_contra; rename_i k; exact hp (by simp [hv, k])
    have nv' : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl'.1 k hv'
    have nv := fl.2 hv
    simp [X0, orb, stp, h, h', f, f', hv, hv', nv, nv', lv_ss]; rw [← k]
end
noncomputable def X (d : G) (J : Nat) (s : Nat × G) : Rat := X0 J (orb 0 0 s.2 s.1) (orb d 0 s.2 s.1)
theorem X_bd (d : G) (J : Nat) (s : Nat × G) : 0 ≤ X d J s ∧ X d J s ≤ 1 := X0_bd _ _ _
theorem X_step (d : G) (J : Nat) (s : Nat × G) (h : ¬ Att d s) : X d J (f0 s) + X d J (f1 s) = 2*X d J s := by
  obtain ⟨t, z⟩ := s
  have r1 := orb_r2 0 0 z t; have r2 := orb_r2 d 0 z t
  have sy := fun z t => X0_sym J (orb 0 0 z t) (orb d 0 z t) (orb_r2 ..) (orb_r2 ..)
  have c1 : (orb 0 0 z t).r = 0 ∨ (orb 0 0 z t).r = 1 ∨ (orb 0 0 z t).r = 2 := by omega
  have c2 : (orb d 0 z t).r = 0 ∨ (orb d 0 z t).r = 1 ∨ (orb d 0 z t).r = 2 := by omega
  unfold X; simp only [f0, f1]
  rcases c1 with k | k | k <;> rcases c2 with k' | k' | k'
  · refine X00 J k k' ?_
    false_or_by_contra; rename_i q; exact h ⟨k, k', q⟩
  · rw [sy, sy, sy]; exact X10 J k' k
  · rw [sy, sy, sy]; exact X20 J k' k
  · exact X10 J k k'
  · exact XU J (by omega) (by omega)
  · exact X12 J k k'
  · exact X20 J k k'
  · rw [sy, sy, sy]; exact X12 J k' k
  · exact XU J (by omega) (by omega)
theorem X_att (d : G) (J : Nat) (s : Nat × G) (h : Att d s) :
    X d J (f0 s) + X d J (f1 s) = if Att0 d s then 2*h0 (J+1) else 2*X d (J+1) s := by
  have := XA (z := s.2) (t := s.1) J h.1 h.2.1 h.2.2
  unfold X; simp only [f0, f1]; rw [this]
  by_cases k : (orb 0 0 s.2 s.1).m = (orb d 0 s.2 s.1).m
  · rw [if_pos k, if_pos ⟨h, k⟩]
  · rw [if_neg k, if_neg (fun q => k q.2)]
theorem X_level0 (d : G) (J : Nat) (s : Nat × G) (h : Att0 d s) : X d J s = 0 := by
  unfold X X0; rw [if_pos (by rw [h.1.1, h.1.2.1]), h.2, show ∀ m, lv m m = 0 by unfold lv; omega, Sv_0]
theorem X_level (d : G) (s : Nat × G) (h : Att d s) (h0 : ¬ Att0 d s) : X d 0 s = 1 := by
  unfold X X0; rw [if_pos (by rw [h.1, h.2.1])]
  have : lv (orb 0 0 s.2 s.1).m (orb d 0 s.2 s.1).m ≠ 0 := fun k => h0 ⟨h, by unfold lv at k; omega⟩
  obtain ⟨i, hi⟩ : ∃ i, lv (orb 0 0 s.2 s.1).m (orb d 0 s.2 s.1).m = i+1 := ⟨lv (orb 0 0 s.2 s.1).m (orb d 0 s.2 s.1).m - 1, by omega⟩
  rw [hi]; rfl

/-! equal states: no active time after merging -/
def Ug (d : G) (s : Nat × G) : Prop :=
  (orb 0 0 s.2 s.1).v = (orb d 0 s.2 s.1).v ∧ (orb 0 0 s.2 s.1).r = (orb d 0 s.2 s.1).r ∧ (orb 0 0 s.2 s.1).m = (orb d 0 s.2 s.1).m
theorem FuD_Ug (d : G) (s : Nat × G) (h : FuD d s) : Ug d s := decided_state d s.1 s.2 h
theorem Ug_ass (d : G) (s : Nat × G) (h : Ug d s) : Ug d (f0 s) ∧ Ug d (f1 s) := by
  obtain ⟨t, z⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have k : ∀ o o' : Orb, o.v = o'.v → o.r = o'.r → o.m = o'.m → (stp o).v = (stp o').v ∧ (stp o).r = (stp o').r ∧ (stp o).m = (stp o').m := by
    intro o o' a b c; unfold stp; rw [a, b, c]; (repeat' split) <;> simp
  refine ⟨k _ _ h1 h2 h3, ?_⟩
  have e : z + p^t = z + p^t*1 := by grind
  have s := orb_shift 0 0 z t 1; have s' := orb_shift d 0 z t 1
  rw [← e] at s s'
  show (stp (orb 0 0 (z+p^t) t)).v = (stp (orb d 0 (z+p^t) t)).v ∧ (stp (orb 0 0 (z+p^t) t)).r = (stp (orb d 0 (z+p^t) t)).r ∧ (stp (orb 0 0 (z+p^t) t)).m = (stp (orb d 0 (z+p^t) t)).m
  refine k _ _ ?_ (by rw [s.1, s'.1, h2]) (by rw [s.2.1, s'.2.1, h3])
  rcases s.2.2.2 with ⟨c, c2⟩ | ⟨c, _, m, hm, c2⟩ | ⟨c, _, m, hm, c2⟩ <;>
  rcases s'.2.2.2 with ⟨c', c2'⟩ | ⟨c', _, m', hm', c2'⟩ | ⟨c', _, m', hm', c2'⟩ <;> try omega
  · rw [c2, c2', h1, h3]
  · obtain rfl : m = m' := by omega
    rw [c2, c2', h1]
  · obtain rfl : m = m' := by omega
    rw [c2, c2', h1]
theorem Ug_natt (d : G) (s : Nat × G) (h : Ug d s) : ¬ Att d s := fun k => k.2.2 (by rw [h.1])
theorem Ug_act (d : G) (j n : Nat) (s : Nat × G) (h : Ug d s) : act d (j+1) n s = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [act]; rw [if_neg (Ug_natt d s h), ih _ (Ug_ass d s h).1, ih _ (Ug_ass d s h).2]; grind
theorem Ug_zz (d : G) (n : Nat) (s : Nat × G) (h : Ug d s) : zz d n s = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [zz]; rw [if_neg (fun k => Ug_natt d s h k.1), ih _ (Ug_ass d s h).1, ih _ (Ug_ass d s h).2]; grind
theorem Ug_X (d : G) (J : Nat) (s : Nat × G) (h : Ug d s) : X d J s = 0 := by
  unfold X X0; rw [if_pos h.2.1, h.2.2, show ∀ m, lv m m = 0 by unfold lv; omega, Sv_0]
theorem act_bd (d : G) (j n : Nat) (s : Nat × G) : 0 ≤ act d j n s ∧ act d j n s ≤ 1 := by
  induction n generalizing j s with
  | zero => cases j <;> simp only [act] <;> grind
  | succ n ih =>
    cases j with
    | zero => simp only [act]; grind
    | succ j =>
      simp only [act]
      have := ih j (f0 s); have := ih j (f1 s); have := ih (j+1) (f0 s); have := ih (j+1) (f1 s)
      split <;> grind
theorem zz_bd (d : G) (n : Nat) (s : Nat × G) : 0 ≤ zz d n s ∧ zz d n s ≤ (n:Rat) := by
  induction n generalizing s with
  | zero => simp only [zz]; grind
  | succ n ih => simp only [zz]; have := ih (f0 s); have := ih (f1 s); rw [Rat.natCast_add]; split <;> grind
theorem act_mono (d : G) (j n : Nat) (s : Nat × G) : act d (j+1) n s ≤ act d j n s := by
  induction n generalizing j s with
  | zero => cases j <;> simp only [act] <;> grind
  | succ n ih =>
    cases j with
    | zero => exact (act_bd d _ _ _).2
    | succ j =>
      simp only [act]
      have := ih j (f0 s); have := ih j (f1 s); have := ih (j+1) (f0 s); have := ih (j+1) (f1 s)
      split <;> grind
theorem zz_mono1 (d : G) (n : Nat) (s : Nat × G) : zz d n s ≤ zz d (n+1) s := by
  induction n generalizing s with
  | zero => have := (zz_bd d (0+1) s).1; simp only [zz] at *; exact this
  | succ n ih => rw [zz, zz]; have := ih (f0 s); have := ih (f1 s); split <;> grind
theorem zz_mono (d : G) {n m : Nat} (h : n ≤ m) (s : Nat × G) : zz d n s ≤ zz d m s := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih => exact Rat.le_trans ih (zz_mono1 d _ s)

/-- **lower bound** (step 2): P(N > J) ≥ a E[Z in m digits], with a about h(J) -/
theorem act_lower (d : G) (J0 m0 : Nat) (a : Rat) (ha : 0 ≤ a) (ha2 : a ≤ h0 J0*(1 - a*(m0:Rat))) (ha1 : a*(m0:Rat) ≤ 1)
    (n J m : Nat) (hJ : J ≤ J0) (hm : m ≤ m0) (s : Nat × G) :
    X d J s*(1 - a*(m0:Rat)) + a*zz d m s ≤ act d (J+1) n s + Tree.q f0 f1 (FuD d) n s := by
  have hm' : (m:Rat) ≤ (m0:Rat) := by exact_mod_cast hm
  induction n generalizing J m s with
  | zero =>
    simp only [act, Tree.q]
    by_cases h : FuD d s
    · rw [Ug_X d J s (FuD_Ug d s h), Ug_zz d m s (FuD_Ug d s h)]; simp [h]
    · rw [if_neg h]
      have k := X_bd d J s; have k2 := (zz_bd d m s).2
      have := Rat.mul_le_mul_of_nonneg_right k.2 (show 0 ≤ 1 - a*(m0:Rat) by grind)
      have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans k2 hm') ha
      grind
  | succ n ih =>
    have q0 := fun s => (Tree.q_le (f := f0) (g := f1) (Fu := FuD d) n s).1
    have hz : ∃ m', m' ≤ m ∧ zz d m s ≤ (if Att0 d s then 1 else 0) + (zz d m' (f0 s) + zz d m' (f1 s))/2 := by
      cases m with
      | zero => exact ⟨0, Nat.le_refl _, by simp only [zz]; split <;> grind⟩
      | succ m => exact ⟨m, by omega, by simp only [zz]; exact Rat.le_refl⟩
    obtain ⟨m', hm1, hz⟩ := hz
    have hm2 : (m':Rat) ≤ (m0:Rat) := by exact_mod_cast (Nat.le_trans hm1 hm)
    have hz2 := Rat.mul_le_mul_of_nonneg_left hz ha
    simp only [act, Tree.q]
    by_cases hA : Att d s
    · rw [if_pos hA]
      cases J with
      | zero =>
        have k := X_bd d 0 s; have k2 := (zz_bd d m s).2
        have := Rat.mul_le_mul_of_nonneg_right k.2 (show 0 ≤ 1 - a*(m0:Rat) by grind)
        have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans k2 hm') ha
        have := q0 (f0 s); have := q0 (f1 s)
        simp only [act]; grind
      | succ J =>
        have i0 := ih J m' (by omega) (by omega) (f0 s) hm2; have i1 := ih J m' (by omega) (by omega) (f1 s) hm2
        have x := X_att d J s hA
        by_cases h00 : Att0 d s
        · rw [if_pos h00] at x hz2; rw [X_level0 d _ s h00]
          have hh := h0_anti (show J+1 ≤ J0 from hJ)
          have := Rat.mul_le_mul_of_nonneg_right hh (show 0 ≤ 1 - a*(m0:Rat) by grind)
          have : X d J (f1 s) = 2*h0 (J+1) - X d J (f0 s) := by grind
          rw [this] at i1; grind
        · rw [if_neg h00] at x hz2
          have : X d J (f1 s) = 2*X d (J+1) s - X d J (f0 s) := by grind
          rw [this] at i1; grind
    · rw [if_neg hA]
      have i0 := ih J m' hJ (by omega) (f0 s) hm2; have i1 := ih J m' hJ (by omega) (f1 s) hm2
      have x := X_step d J s hA
      rw [if_neg (fun k => hA k.1)] at hz2
      have : X d J (f1 s) = 2*X d J s - X d J (f0 s) := by grind
      rw [this] at i1; grind

/-! sums -/
def psum (F : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => psum F n + F n
/-- **upper bound for the sums**: E[min(N, j)] ≤ (h(0)+...+h(j-1)) E[Z] -/
theorem act_upper (d : G) (H : Rat) (L : Nat) (hH : ∀ j, j ≤ L → psum h0 j ≤ H) (n j : Nat) (hj : j ≤ L) (s : Nat × G) :
    psum (fun i => act d (i+1) n s) j ≤ psum (fun J => X d J s) j + H*zz d n s := by
  have hH0 : 0 ≤ H := hH 0 (Nat.zero_le _)
  have lin : ∀ (F F' F'' : Nat → Rat) (j : Nat), (∀ i, F i = (F' i + F'' i)/2) → psum F j = (psum F' j + psum F'' j)/2 := by
    intro F F' F'' j h; induction j with
    | zero => simp only [psum]; grind
    | succ j ih => simp only [psum, ih, h]; grind
  have scale : ∀ (F G : Nat → Rat) (j : Nat), F 0 = 1 → (∀ i, F (i+1) = G i) → psum F (j+1) = 1 + psum G j := by
    intro F G j h1 h2; induction j with
    | zero => simp only [psum, h1]; grind
    | succ j ih => rw [psum, ih, h2]; simp only [psum]; grind
  induction n generalizing j s with
  | zero =>
    have a : ∀ j, psum (fun i => act d (i+1) 0 s) j = 0 := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [psum, ih]; simp only [act]; grind
    have b : ∀ j, 0 ≤ psum (fun J => X d J s) j := by
      intro j; induction j with
      | zero => exact Rat.le_refl
      | succ j ih => simp only [psum]; have := (X_bd d j s).1; grind
    rw [a]; simp only [zz]; have := b j; grind
  | succ n ih =>
    by_cases hA : Att d s
    · cases j with
      | zero => simp only [psum]; have := Rat.mul_nonneg hH0 (zz_bd d (n+1) s).1; grind
      | succ j =>
        have i0 := ih j (by omega) (f0 s); have i1 := ih j (by omega) (f1 s)
        rw [scale (fun i => act d (i+1) (n+1) s) (fun i => (act d (i+1) n (f0 s) + act d (i+1) n (f1 s))/2) j
          (by simp only [act]; rw [if_pos hA]; grind) (fun i => by rw [act, if_pos hA]),
          lin (fun i => (act d (i+1) n (f0 s) + act d (i+1) n (f1 s))/2) _ _ j (fun i => rfl)]
        by_cases h00 : Att0 d s
        · have h1 := hH (j+1) hj
          rw [scale h0 (fun i => (X d i (f0 s) + X d i (f1 s))/2) j rfl (fun i => by rw [X_att d i s hA, if_pos h00]; grind),
            lin (fun i => (X d i (f0 s) + X d i (f1 s))/2) _ _ j (fun i => rfl)] at h1
          have : ∀ j, psum (fun J => X d J s) j = 0 := by
            intro j; induction j with
            | zero => rfl
            | succ j ih => simp only [psum, ih, X_level0 d j s h00]; grind
          rw [this]; simp only [zz]; rw [if_pos h00]; grind
        · rw [scale (fun J => X d J s) (fun i => (X d i (f0 s) + X d i (f1 s))/2) j (X_level d s hA h00) (fun i => by rw [X_att d i s hA, if_neg h00]; grind),
            lin (fun i => (X d i (f0 s) + X d i (f1 s))/2) _ _ j (fun i => rfl)]
          simp only [zz]; rw [if_neg h00]; grind
    · have i0 := ih j hj (f0 s); have i1 := ih j hj (f1 s)
      rw [lin (fun i => act d (i+1) (n+1) s) (fun i => act d (i+1) n (f0 s)) (fun i => act d (i+1) n (f1 s)) j (fun i => by simp only [act]; rw [if_neg hA]),
        lin (fun J => X d J s) (fun J => X d J (f0 s)) (fun J => X d J (f1 s)) j (fun i => by have := X_step d i s hA; grind)]
      simp only [zz]; rw [if_neg (fun k => hA k.1)]; grind

/-- a path that meets j+1 active times either meets them within k digits or is not decided with k digits -/
theorem act_cut (d : G) (j k n : Nat) (s : Nat × G) :
    act d (j+1) (k+n) s ≤ Tree.q f0 f1 (FuD d) k s + act d (j+1) k s := by
  induction k generalizing j s with
  | zero =>
    simp only [act, Tree.q, Nat.zero_add]
    by_cases h : FuD d s
    · rw [Ug_act d j n s (FuD_Ug d s h), if_pos h]; grind
    · rw [if_neg h]; have := (act_bd d (j+1) n s).2; grind
  | succ k ih =>
    rw [show k+1+n = k+n+1 by omega]; simp only [act, Tree.q]
    by_cases hA : Att d s
    · simp only [hA, if_true]
      cases j with
      | zero =>
        have a := (Tree.q_le (f := f0) (g := f1) (Fu := FuD d) k (f0 s)).1; have b := (Tree.q_le (f := f0) (g := f1) (Fu := FuD d) k (f1 s)).1
        simp only [act]; grind
      | succ j => have := ih j (f0 s); have := ih j (f1 s); grind
    · simp only [hA, if_false]; have := ih j (f0 s); have := ih j (f1 s); grind
end G

namespace G
open Classical
/-! ### Duration of the active excursions (step 5) -/
/-- rational powers -/
def pp (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => x*pp x n
theorem pp_pos {x : Rat} (h : 0 < x) (n : Nat) : 0 < pp x n := by
  induction n with
  | zero => simp only [pp]; grind
  | succ n ih => exact Rat.mul_pos h ih
theorem pp_add (x : Rat) (n m : Nat) : pp x (n+m) = pp x n*pp x m := by
  induction n with
  | zero => rw [Nat.zero_add]; simp only [pp]; grind
  | succ n ih => rw [show n+1+m = n+m+1 by omega]; simp only [pp, ih]; grind
theorem pp_mul (x : Rat) (n m : Nat) : pp x (n*m) = pp (pp x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ, Nat.add_comm, pp_add, ih]; rfl
theorem pp_mulb (x y : Rat) (n : Nat) : pp (x*y) n = pp x n*pp y n := by
  induction n with
  | zero => simp only [pp]; grind
  | succ n ih => simp only [pp, ih]; grind
theorem pp_le {x y : Rat} (h : 0 < x) (hy : x ≤ y) (n : Nat) : pp x n ≤ pp y n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [pp]
    have := Rat.mul_le_mul_of_nonneg_left ih (Rat.le_of_lt h)
    have := Rat.mul_le_mul_of_nonneg_right hy (Rat.le_of_lt (pp_pos (show 0 < y by grind) n)); grind
theorem pp_ge1 {y : Rat} (h : 1 ≤ y) (n : Nat) : 1 ≤ pp y n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [pp]; have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ pp y n by grind); grind
theorem rle {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
/-- weight of the state: generating function of the time left until the excursion ends -/
def ge (g1 g2 x : Rat) (o o' : Orb) : Rat :=
  if o.r = o'.r then 1
  else if o.r = 0 then (if o'.r = 1 then g1 else g2)
  else if o'.r = 0 then (if o.r = 1 then g1 else g2)
  else x*g1
theorem ge_sym (g1 g2 x : Rat) (o o' : Orb) (h : o.r ≤ 2) (h' : o'.r ≤ 2) : ge g1 g2 x o o' = ge g1 g2 x o' o := by
  obtain ⟨v, r, m, P⟩ := o; obtain ⟨v', r', m', P'⟩ := o'
  unfold ge; simp only at *
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have : r' = 0 ∨ r' = 1 ∨ r' = 2 := by omega
  rcases ‹r = 0 ∨ r = 1 ∨ r = 2› with rfl | rfl | rfl <;> rcases ‹r' = 0 ∨ r' = 1 ∨ r' = 2› with rfl | rfl | rfl <;> simp
section
variable {a b : G} {P Q : Rat} {t : Nat} {z : G} {g1 g2 x : Rat}
theorem g20 (e2 : 2*g2 = x*(g1 + x*g1)) (h : (orb a P z t).r = 2) (h' : (orb b Q z t).r = 0) :
    x*(ge g1 g2 x (orb a P z (t+1)) (orb b Q z (t+1)) + ge g1 g2 x (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1))) = 2*ge g1 g2 x (orb a P z t) (orb b Q z t) := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h' 1; have g := orb_rmP a P z t 1
  rw [← e] at f g
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  by_cases hv : Even (orb b Q z t).v
  · have nv : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl.1 k hv
    simp [ge, orb, stp, h, h', f, g, hv, nv]; grind
  · have nv := fl.2 hv
    simp [ge, orb, stp, h, h', f, g, hv, nv]; grind
theorem g10 (e1 : 2*g1 = x*(1 + g2)) (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 0) :
    x*(ge g1 g2 x (orb a P z (t+1)) (orb b Q z (t+1)) + ge g1 g2 x (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1))) = 2*ge g1 g2 x (orb a P z t) (orb b Q z t) := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h' 1; have g := orb_rmP a P z t 1
  rw [← e] at f g
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  by_cases hv : Even (orb b Q z t).v
  · have nv : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl.1 k hv
    simp [ge, orb, stp, h, h', f, g, hv, nv]; grind
  · have nv := fl.2 hv
    simp [ge, orb, stp, h, h', f, g, hv, nv]; grind
theorem g12 (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 2) :
    x*(ge g1 g2 x (orb a P z (t+1)) (orb b Q z (t+1)) + ge g1 g2 x (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1))) = 2*ge g1 g2 x (orb a P z t) (orb b Q z t) := by
  have e : z + p^t = z + p^t*1 := by grind
  have g := orb_rmP a P z t 1; have g' := orb_rmP b Q z t 1
  rw [← e] at g g'
  simp [ge, orb, stp, h, h', g, g']; grind
/-- states that are aligned and not active stay aligned -/
theorem gU (hx : x ≤ 1) (h : (orb a P z t).r = (orb b Q z t).r) (hp : (orb a P z t).r = 0 → (Even (orb a P z t).v ↔ Even (orb b Q z t).v)) :
    x*(ge g1 g2 x (orb a P z (t+1)) (orb b Q z (t+1)) + ge g1 g2 x (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1))) ≤ 2*ge g1 g2 x (orb a P z t) (orb b Q z t) := by
  have e : z + p^t = z + p^t*1 := by grind
  have k : (orb a P z (t+1)).r = (orb b Q z (t+1)).r ∧ (orb a P (z+p^t) (t+1)).r = (orb b Q (z+p^t) (t+1)).r := by
    have r2 := orb_r2 a P z t
    have c : (orb a P z t).r = 0 ∨ (orb a P z t).r = 1 ∨ (orb a P z t).r = 2 := by omega
    rcases c with c | c
    · have c' := h.symm.trans c
      have f := orb_free c 1; have f' := orb_free c' 1
      rw [← e] at f f'
      have fl := flip (v := (orb a P z t).v) (orb a P z t).m
      have fl' := flip (v := (orb b Q z t).v) (orb b Q z t).m
      have hp := hp c
      constructor
      · simp only [orb, stp, c, c', if_true]; by_cases hv : Even (orb a P z t).v
        · simp [hv, hp.1 hv]
        · have : ¬ Even (orb b Q z t).v := fun k => hv (hp.2 k)
          simp [hv, this]
      · simp only [orb, stp, f, f', if_true, fl, fl']; by_cases hv : Even (orb a P z t).v
        · simp [hv, hp.1 hv]
        · have : ¬ Even (orb b Q z t).v := fun k => hv (hp.2 k)
          simp [hv, this]
    · have g := orb_rmP a P z t 1; have g' := orb_rmP b Q z t 1
      rw [← e] at g g'
      rcases c with c | c <;> have c' := h.symm.trans c <;> simp [orb, stp, c, c', g, g']
  unfold ge; rw [if_pos k.1, if_pos k.2, if_pos h]; grind
theorem gA (h : (orb a P z t).r = 0) (h' : (orb b Q z t).r = 0) (hp : ¬ (Even (orb a P z t).v ↔ Even (orb b Q z t).v)) :
    ge g1 g2 x (orb a P z (t+1)) (orb b Q z (t+1)) = g2 ∧ ge g1 g2 x (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)) = g2 := by
  have e : z + p^t = z + p^t*1 := by grind
  have f := orb_free h 1; have f' := orb_free h' 1
  rw [← e] at f f'
  have fl := flip (v := (orb a P z t).v) (orb a P z t).m
  have fl' := flip (v := (orb b Q z t).v) (orb b Q z t).m
  by_cases hv : Even (orb a P z t).v
  · have hv' : ¬ Even (orb b Q z t).v := fun k => hp (by simp [hv, k])
    have nv : ¬ Even ((orb a P z t).v + 3^(orb a P z t).m*1) := fun k => fl.1 k hv
    have nv' := fl'.2 hv'
    constructor <;> simp [ge, orb, stp, h, h', f, f', hv, hv', nv, nv']
  · have hv' : Even (orb b Q z t).v := by false_or_by_contra; rename_i k; exact hp (by simp [hv, k])
    have nv' : ¬ Even ((orb b Q z t).v + 3^(orb b Q z t).m*1) := fun k => fl'.1 k hv'
    have nv := fl.2 hv
    constructor <;> simp [ge, orb, stp, h, h', f, f', hv, hv', nv, nv']
end
/-- j+1 active times in k digits: proportion ≤ y^k (x g2)^j, with y = 1/x -/
theorem act_few (d : G) {x y g1 g2 : Rat} (hx0 : 0 < x) (hx : x ≤ 1) (hxy : x*y = 1) (e1 : 2*g1 = x*(1+g2)) (e2 : 2*g2 = x*(g1+x*g1))
    (g1p : 0 < g1) (g2p : 0 < g2) (j k : Nat) (s : Nat × G) :
    act d (j+1) k s ≤ pp y k*pp (x*g2) j*ge g1 g2 x (orb 0 0 s.2 s.1) (orb d 0 s.2 s.1) := by
  have hy : 0 < y := by
    false_or_by_contra
    have := Rat.mul_nonneg (Rat.le_of_lt hx0) (show 0 ≤ -y by grind); grind
  have hy1 : 1 ≤ y := by have := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt hy); grind
  have hf := Rat.mul_pos hx0 g2p
  have gp : ∀ o o', 0 < ge g1 g2 x o o' := by
    intro o o'; have := Rat.mul_pos hx0 g1p; unfold ge; (repeat' split) <;> grind
  induction k generalizing j s with
  | zero =>
    simp only [act]
    exact Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (pp_pos hy _) (pp_pos hf _)) (gp _ _))
  | succ k ih =>
    obtain ⟨t, z⟩ := s
    have yk := pp_pos hy k
    simp only [act]
    by_cases hA : Att d (t,z)
    · rw [if_pos hA]
      have hge : ge g1 g2 x (orb 0 0 z t) (orb d 0 z t) = 1 := by unfold ge; rw [if_pos (by rw [hA.1, hA.2.1])]
      rw [hge]
      cases j with
      | zero => have := pp_ge1 hy1 (k+1); simp only [act]; rw [show pp (x*g2) 0 = 1 from rfl]; grind
      | succ j =>
        have i0 := ih j (f0 (t,z)); have i1 := ih j (f1 (t,z))
        have := gA (g1 := g1) (g2 := g2) (x := x) hA.1 hA.2.1 hA.2.2
        simp only [f0, f1] at *
        rw [this.1] at i0; rw [this.2] at i1
        have : pp y (k+1)*pp (x*g2) (j+1)*1 = (x*y)*(pp y k*pp (x*g2) j*g2) := by simp only [pp]; grind
        rw [this, hxy]; grind
    · rw [if_neg hA]
      have i0 := ih j (f0 (t,z)); have i1 := ih j (f1 (t,z))
      have key : x*(ge g1 g2 x (orb 0 0 z (t+1)) (orb d 0 z (t+1)) + ge g1 g2 x (orb 0 0 (z+p^t) (t+1)) (orb d 0 (z+p^t) (t+1))) ≤ 2*ge g1 g2 x (orb 0 0 z t) (orb d 0 z t) := by
        have r1 := orb_r2 0 0 z t; have r2 := orb_r2 d 0 z t
        have sy := fun z t => ge_sym g1 g2 x (orb 0 0 z t) (orb d 0 z t) (orb_r2 ..) (orb_r2 ..)
        by_cases c : (orb 0 0 z t).r = (orb d 0 z t).r
        · refine gU hx c (fun c0 => ?_)
          false_or_by_contra; rename_i q; exact hA ⟨c0, by simp only; omega, q⟩
        · have c1 : (orb 0 0 z t).r = 0 ∨ (orb 0 0 z t).r = 1 ∨ (orb 0 0 z t).r = 2 := by omega
          have c2 : (orb d 0 z t).r = 0 ∨ (orb d 0 z t).r = 1 ∨ (orb d 0 z t).r = 2 := by omega
          rcases c1 with k | k | k <;> rcases c2 with k' | k' | k' <;> try omega
          · rw [sy, sy, sy]; exact rle (g10 e1 k' k)
          · rw [sy, sy, sy]; exact rle (g20 e2 k' k)
          · exact rle (g10 e1 k k')
          · exact rle (g12 k k')
          · exact rle (g20 e2 k k')
          · rw [sy, sy, sy]; exact rle (g12 k' k)
      simp only [f0, f1] at *
      have A0 := Rat.mul_pos yk (pp_pos hf j)
      have B := Rat.mul_le_mul_of_nonneg_left key (show 0 ≤ y*(pp y k*pp (x*g2) j) from Rat.le_of_lt (Rat.mul_pos hy A0))
      generalize ge g1 g2 x (orb 0 0 z (t+1)) (orb d 0 z (t+1)) = A at *
      generalize ge g1 g2 x (orb 0 0 (z+p^t) (t+1)) (orb d 0 (z+p^t) (t+1)) = A' at *
      have : y*(pp y k*pp (x*g2) j)*(x*(A+A')) = (x*y)*(pp y k*pp (x*g2) j*A + pp y k*pp (x*g2) j*A') := by grind
      rw [this, hxy] at B
      simp only [pp]; grind
end G

namespace G
open Classical
/-! ### Facts about h(n) = C(2n,n)/4^n -/
theorem mle {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a*c ≤ b*c := Rat.mul_le_mul_of_nonneg_right h hc
theorem mll {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c*a ≤ c*b := Rat.mul_le_mul_of_nonneg_left h hc
theorem sqle {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : a*a ≤ b*b := by
  have := mle h ha; have := mll h (show 0 ≤ b by grind); grind
theorem lesq {a b : Rat} (hb : 0 ≤ b) (h : a*a ≤ b*b) : a ≤ b := by
  false_or_by_contra; rename_i k
  have k : b < a := by grind
  have := mll (Rat.le_of_lt k) hb
  have := Rat.mul_lt_mul_of_pos_right k (show 0 < a by grind); grind
theorem ncs (n : Nat) : ((n+1:Nat):Rat) = (n:Rat)+1 := by rw [Rat.natCast_add]; rfl
theorem nc0 (n : Nat) : (0:Rat) ≤ (n:Rat) := by exact_mod_cast Nat.zero_le n
theorem p4_pos (m : Nat) : 0 < p4' m := by
  induction m with
  | zero => simp only [p4']; grind
  | succ m ih => simp only [p4']; grind
theorem bin_rec (m : Nat) : (m+1)*bin (2*(m+1)) (m+1) = 2*((2*m+1)*bin (2*m) m) := by
  have a : bin (2*(m+1)) (m+1) = 2*bin (2*m+1) (m+1) := by
    rw [show 2*(m+1) = 2*m+1+1 by omega]; simp only [bin]
    have := bin_sym (2*m+1) m (m+1) (by omega)
    simp only [bin] at this; omega
  have b := bin_abs (2*m) m
  rw [a, ← b]; grind
theorem h0_rec (n : Nat) : 2*((n:Rat)+1)*h0 (n+1) = (2*(n:Rat)+1)*h0 n := by
  have a := h0_bin n; have b := h0_bin (n+1); have c := bin_rec n; have p := p4_pos n
  have c' : ((n:Rat)+1)*((bin (2*(n+1)) (n+1):Nat):Rat) = 2*((2*(n:Rat)+1)*((bin (2*n) n:Nat):Rat)) := by
    rw [← ncs]; exact_mod_cast c
  rw [← a, ← b] at c'; simp only [p4'] at c'
  have : (2*((n:Rat)+1)*h0 (n+1))*(2*p4' n) = ((2*(n:Rat)+1)*h0 n)*(2*p4' n) := by grind
  have k : 2*p4' n ≠ 0 := by grind
  have e := congrArg (· * (2*p4' n)⁻¹) this
  simp only [Rat.mul_assoc] at e
  have i := Rat.mul_inv_cancel _ k
  grind
theorem h0_0 : h0 0 = 1 := rfl
theorem h0_pos (n : Nat) : 0 < h0 n := by
  induction n with
  | zero => rw [h0_0]; grind
  | succ n ih =>
    have r := h0_rec n; have := nc0 n
    have : 0 < (2*(n:Rat)+1)*h0 n := Rat.mul_pos (by grind) ih
    false_or_by_contra; rename_i k
    have := mll (show h0 (n+1) ≤ 0 by grind) (show 0 ≤ 2*((n:Rat)+1) by grind); grind
theorem psum_h0 (n : Nat) : psum h0 n = 2*(n:Rat)*h0 n := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => simp only [psum]; have := h0_rec n; rw [ncs]; grind
theorem psum_mono {F : Nat → Rat} (h : ∀ i, 0 ≤ F i) {n m : Nat} (l : n ≤ m) : psum F n ≤ psum F m := by
  induction l with
  | refl => exact Rat.le_refl
  | step _ ih => simp only [psum]; have := h ‹_›; grind
theorem nh0_ge (n : Nat) (h : 1 ≤ n) : 1 ≤ 2*(n:Rat)*h0 n := by
  rw [← psum_h0]; have := psum_mono (fun i => (h0_bd i).1) h; simp only [psum, h0_0] at this; grind
theorem nh0_mono {n m : Nat} (l : n ≤ m) : (n:Rat)*h0 n ≤ (m:Rat)*h0 m := by
  have := psum_mono (fun i => (h0_bd i).1) l; rw [psum_h0, psum_h0] at this; grind
def cq (n : Nat) : Rat := (n:Rat)*(h0 n*h0 n)
theorem cq_mono1 (n : Nat) : cq n ≤ cq (n+1) := by
  have r := h0_rec n; have := nc0 n; unfold cq; rw [ncs]
  have hh := Rat.mul_pos (h0_pos n) (h0_pos n)
  have e : (4*((n:Rat)+1))*(((n:Rat)+1)*(h0 (n+1)*h0 (n+1))) = ((2*(n:Rat)+1)*h0 n)*((2*(n:Rat)+1)*h0 n) := by rw [← r]; grind
  false_or_by_contra; rename_i k
  have := mll (show ((n:Rat)+1)*(h0 (n+1)*h0 (n+1)) ≤ (n:Rat)*(h0 n*h0 n) by grind) (show 0 ≤ 4*((n:Rat)+1) by grind)
  have k' := Rat.mul_lt_mul_of_pos_left (show ((n:Rat)+1)*(h0 (n+1)*h0 (n+1)) < (n:Rat)*(h0 n*h0 n) by grind) (show 0 < 4*((n:Rat)+1) by grind)
  rw [e] at k'; grind
theorem cq_mono {n m : Nat} (l : n ≤ m) : cq n ≤ cq m := by
  induction l with
  | refl => exact Rat.le_refl
  | step _ ih => exact Rat.le_trans ih (cq_mono1 _)
theorem cq_ge (n : Nat) (h : 1 ≤ n) : 1/4 ≤ cq n := by
  have := cq_mono h; have r := h0_rec 0; rw [h0_0] at r
  have : h0 1 = 1/2 := by simp at r; grind
  have : cq 1 = 1/4 := by unfold cq; rw [this]; simp; grind
  grind
theorem h0_up (n : Nat) : ((n:Rat)+1)*(h0 n*h0 n) ≤ 1 := by
  induction n with
  | zero => rw [h0_0]; simp; grind
  | succ n ih =>
    have r := h0_rec n; have n0 := nc0 n; rw [ncs]
    have nn := Rat.mul_nonneg n0 n0
    have hh := Rat.mul_pos (h0_pos n) (h0_pos n)
    have e : (4*(((n:Rat)+1)*((n:Rat)+1)))*(h0 (n+1)*h0 (n+1)) = ((2*(n:Rat)+1)*(2*(n:Rat)+1))*(h0 n*h0 n) := by
      have : (4*(((n:Rat)+1)*((n:Rat)+1)))*(h0 (n+1)*h0 (n+1)) = (2*((n:Rat)+1)*h0 (n+1))*(2*((n:Rat)+1)*h0 (n+1)) := by grind
      rw [this, r]; grind
    have k : ((n:Rat)+1+1)*((2*(n:Rat)+1)*(2*(n:Rat)+1)) ≤ (4*(((n:Rat)+1)*((n:Rat)+1)))*((n:Rat)+1) := by grind
    have k1 := mle k (Rat.le_of_lt hh)
    have pp : 0 < 4*(((n:Rat)+1)*((n:Rat)+1)) := by grind
    have k2 := mll ih (Rat.le_of_lt pp)
    false_or_by_contra; rename_i g
    have k3 := Rat.mul_lt_mul_of_pos_left (show 1 < ((n:Rat)+1+1)*(h0 (n+1)*h0 (n+1)) by grind) pp
    have k4 := congrArg (((n:Rat)+1+1)*·) e
    grind
theorem natMag (x : Rat) : ∃ n : Nat, x ≤ (n:Rat) := by
  obtain ⟨n, h⟩ := natR x; exact ⟨n, by grind⟩
theorem inv_e {x : Rat} (h : 0 < x) : x*x⁻¹ = 1 := Rat.mul_inv_cancel x (by grind)
theorem h0_lim (e : Rat) (he : 0 < e) : ∃ J0, 1 ≤ J0 ∧ ∀ J, J0 ≤ J → h0 J ≤ e := by
  have h2 := Rat.mul_pos he he
  obtain ⟨N, hN⟩ := natMag ((e*e)⁻¹)
  refine ⟨N+1, by omega, fun J hJ => Rat.le_trans (h0_anti hJ) ?_⟩
  refine lesq (Rat.le_of_lt he) ?_
  have u := h0_up (N+1); rw [ncs] at u
  have a := mle hN (Rat.le_of_lt h2); rw [Rat.mul_comm (e*e)⁻¹, inv_e h2] at a
  false_or_by_contra; rename_i g
  have n0 := nc0 N
  have b := Rat.mul_lt_mul_of_pos_left (show e*e < h0 (N+1)*h0 (N+1) by grind) (show 0 < (N:Rat)+1+1 by grind); grind
/-! ### At the root -/
noncomputable def A (d : G) (j n : Nat) : Rat := act d j n (0, 0)
/-- mean number of active times at level 0 among the first n steps -/
noncomputable def Z (d : G) (n : Nat) : Rat := zz d n (0, 0)
/-- 1 - f_n(d) -/
noncomputable def qr (d : G) (n : Nat) : Rat := Tree.q f0 f1 (FuD d) n (0, 0)
theorem X_rad (d : G) (J : Nat) : X d J (0,0) = 0 := by
  unfold X X0 orb lv; simp [Sv_0]
theorem qr_bd (d : G) (n : Nat) : 0 ≤ qr d n ∧ qr d n ≤ 1 := Tree.q_le n _
theorem A_empty (d : G) (j n : Nat) (h : n < j) (s : Nat × G) : act d j n s = 0 := by
  induction n generalizing j s with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ n ih => cases j with
    | zero => omega
    | succ j => simp only [act]; rw [ih j (by omega), ih j (by omega), ih (j+1) (by omega), ih (j+1) (by omega)]; split <;> grind
/-- lower bound at the root -/
theorem lower_bound (d : G) (J m n : Nat) : h0 J*Z d m ≤ (1 + h0 J*(m:Rat))*(A d (J+1) n + qr d n) := by
  have hp := h0_pos J; have hm := nc0 m
  have hD : 0 < 1 + h0 J*(m:Rat) := by have := Rat.mul_nonneg (Rat.le_of_lt hp) hm; grind
  have hi := Rat.mul_inv_cancel (1 + h0 J*(m:Rat)) (by grind)
  have hip : 0 < (1 + h0 J*(m:Rat))⁻¹ := Rat.inv_pos.2 hD
  generalize hI : (1 + h0 J*(m:Rat))⁻¹ = I at *
  have e : 1 - h0 J*I*(m:Rat) = I := by grind
  have k := act_lower d J m (h0 J*I) (Rat.le_of_lt (Rat.mul_pos hp hip)) (by rw [e]; exact Rat.le_refl) (by grind) n J m (Nat.le_refl _) (Nat.le_refl _) (0,0)
  rw [X_rad] at k
  have k2 := mll k (Rat.le_of_lt hD)
  have : (1 + h0 J*(m:Rat))*(0*(1 - h0 J*I*(m:Rat)) + h0 J*I*zz d m (0,0)) = ((1 + h0 J*(m:Rat))*I)*(h0 J*zz d m (0,0)) := by grind
  rw [this, hi] at k2; unfold A Z qr; grind
/-- upper bound at the root -/
theorem upper_bound (d : G) (L n : Nat) : psum (fun i => A d (i+1) n) L ≤ psum h0 L*Z d n := by
  have k := act_upper d (psum h0 L) L (fun j hj => psum_mono (fun i => (h0_bd i).1) hj) n L (Nat.le_refl _) (0,0)
  have : ∀ L, psum (fun J => X d J (0,0)) L = 0 := by
    intro L; induction L with
    | zero => rfl
    | succ L ih => rw [psum, ih, X_rad]; grind
  rw [this] at k; unfold A Z; grind
theorem w2p (n : Nat) : w2 n = ((2^n:Nat):Rat) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [w2, ih, Nat.pow_succ, Rat.natCast_mul]; grind
/-- Theorem 12 in rational form -/
theorem qr_count (d : G) (k : Nat) : qr d k*((2^k:Nat):Rat) = ((2^k - decided d k:Nat):Rat) := by
  have h2 := qD_count d k 0 0
  rw [Nat.zero_add, w2p] at h2
  have := decided_le d k
  have e : ((2^k - decided d k:Nat):Rat) = ((2^k:Nat):Rat) - ((decided d k:Nat):Rat) := by
    have : ((2^k - decided d k:Nat):Rat) + ((decided d k:Nat):Rat) = ((2^k:Nat):Rat) := by rw [← Rat.natCast_add]; congr 1; omega
    grind
  rw [e]; exact h2
theorem qr_rate (d : G) : ∃ C : Nat, 1 ≤ C ∧ ∀ k : Nat, (k:Rat)*(qr d k*qr d k) ≤ (C:Rat) := by
  obtain ⟨C, h⟩ := theorem12 d
  refine ⟨C+1, by omega, fun k => ?_⟩
  have h := h k; have e := qr_count d k
  have hp : (0:Rat) < ((2^k:Nat):Rat) := by exact_mod_cast Nat.pow_pos (show 0 < 2 by omega)
  have h' : (k:Rat)*(((2^k - decided d k:Nat):Rat)*((2^k - decided d k:Nat):Rat)) ≤ (C:Rat)*(((2^k:Nat):Rat)*((2^k:Nat):Rat)) := by exact_mod_cast h
  rw [← e] at h'; generalize ((2^k:Nat):Rat) = w at *
  have hw := Rat.mul_pos hp hp
  rw [ncs]
  false_or_by_contra; rename_i g
  have := Rat.mul_lt_mul_of_pos_right (show (C:Rat) < (k:Rat)*(qr d k*qr d k) by grind) hw; grind
/-- the unmerged proportion tends to 0 -/
theorem qr_lim (d : G) (e : Rat) (he : 0 < e) : ∃ n0, ∀ n, n0 ≤ n → qr d n ≤ e := by
  obtain ⟨C, _, h⟩ := qr_rate d
  obtain ⟨N, hN⟩ := natMag ((C:Rat)*((e*e)⁻¹))
  have h2 := Rat.mul_pos he he
  have hi := Rat.mul_inv_cancel (e*e) (by grind)
  refine ⟨N+1, fun n hn => ?_⟩
  false_or_by_contra; rename_i g
  have a := h n
  have b := sqle (Rat.le_of_lt he) (show e ≤ qr d n by grind)
  have c : (N:Rat)+1 ≤ (n:Rat) := by rw [← ncs]; exact_mod_cast hn
  have f := mll b (nc0 n); have f2 := mle c (Rat.le_of_lt h2)
  have f3 := mle hN (Rat.le_of_lt h2)
  rw [Rat.mul_assoc, Rat.mul_comm (e*e)⁻¹, hi] at f3; grind
/-- **(a)** the mean number of active times at level 0 is bounded -/
theorem Z_lim (d : G) : ∃ B : Nat, 1 ≤ B ∧ ∀ m, Z d m ≤ (B:Rat) := by
  obtain ⟨C, hC1, h⟩ := qr_rate d
  refine ⟨16*C, by omega, fun m => ?_⟩
  have hZ : 0 ≤ Z d m := (zz_bd d m _).1
  obtain ⟨J, hJ1, hJ⟩ : ∃ J, 1 ≤ J ∧ h0 J*(m:Rat) ≤ 1 := by
    refine ⟨m*m+1, by omega, lesq (by grind) ?_⟩
    have u := h0_up (m*m+1); have hh := Rat.mul_pos (h0_pos (m*m+1)) (h0_pos (m*m+1))
    rw [ncs, Rat.natCast_mul] at u; grind
  have b := lower_bound d J m J
  rw [show A d (J+1) J = 0 from A_empty d _ _ (by omega) _] at b
  have q0 := (qr_bd d J).1
  have b2 := mle (show 1 + h0 J*(m:Rat) ≤ 2 by grind) q0
  have b3 : h0 J*Z d m ≤ 2*qr d J := by grind
  have s := sqle (Rat.mul_nonneg (Rat.le_of_lt (h0_pos J)) hZ) b3
  have s1 := mll s (nc0 J)
  have s2 := mle (cq_ge J hJ1) (Rat.mul_nonneg hZ hZ)
  have s3 := h J
  unfold cq at s2
  have s4 : Z d m*Z d m ≤ 16*(C:Rat) := by grind
  have hc : (1:Rat) ≤ (C:Rat) := by exact_mod_cast hC1
  have : ((16*C:Nat):Rat) = 16*(C:Rat) := by rw [Rat.natCast_mul]; rfl
  rw [this]; refine lesq (by grind) ?_
  have := mle (show (1:Rat) ≤ 16*(C:Rat) by grind) (show 0 ≤ 16*(C:Rat) by grind); grind
end G

namespace G
open Classical
/-! ### (a), second half: at least one active time at level 0 -/
def Dv (o o' : Orb) : Prop := o.r = o'.r ∧ o.m = o'.m ∧ o.v ≠ o'.v
def Ben (o : Orb) : Prop := o.r = 0 ∨ (o.r = 1 ∧ ¬ Even o.v) ∨ (o.r = 2 ∧ ¬ Even o.v)
theorem Dv.stp {o o' : Orb} (h : Dv o o') (b : Ben o) (b' : Ben o') (hp : o.r = 0 → (Even o.v ↔ Even o'.v)) : Dv (stp o) (stp o') := by
  obtain ⟨v, r, m, P⟩ := o; obtain ⟨v', r', m', P'⟩ := o'
  obtain ⟨h1, h2, h3⟩ := h; unfold Ben at b b'; simp only at *; subst h1 h2
  rcases b with rfl | ⟨rfl, b⟩ | ⟨rfl, b⟩
  · have hp := hp rfl
    by_cases hv : Even v
    · have hv' := hp.1 hv; simp only [G.stp, hv, hv', if_true]
      exact ⟨rfl, rfl, fun e => h3 (dim_inj hv hv' e)⟩
    · have hv' : ¬ Even v' := fun k => hv (hp.2 k)
      simp only [G.stp, hv, hv', if_true, if_false]; exact ⟨rfl, rfl, h3⟩
  · have b' : ¬ Even v' := by simp at b'; exact b'
    exact ⟨rfl, rfl, fun e => h3 (half3_inj b b' e)⟩
  · exact ⟨rfl, rfl, h3⟩
theorem Dv.shift {a b : G} {z : G} {t : Nat} (h : Dv (orb a 0 z t) (orb b 0 z t)) :
    Dv (orb a 0 (z+p^t) t) (orb b 0 (z+p^t) t) := by
  have e : z + p^t = z + p^t*1 := by grind
  have s := orb_shift a 0 z t 1; have s' := orb_shift b 0 z t 1
  rw [← e] at s s'
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [s.1, s'.1, h1], by rw [s.2.1, s'.2.1, h2], fun k => h3 ?_⟩
  rcases s.2.2.2 with ⟨c, q⟩ | ⟨c, _, m, hm, q⟩ | ⟨c, _, m, hm, q⟩ <;>
  rcases s'.2.2.2 with ⟨c', q'⟩ | ⟨c', _, m', hm', q'⟩ | ⟨c', _, m', hm', q'⟩ <;> try omega
  · rw [q, q', h2] at k; grind
  · have : m = m' := by omega
    rw [q, q', this] at k; grind
  · have : m = m' := by omega
    rw [q, q', this] at k; grind
theorem at_least_one (d : G) (n : Nat) (s : Nat × G) (h : Dv (orb 0 0 s.2 s.1) (orb d 0 s.2 s.1)) :
    1 ≤ act d 1 n s + Tree.q f0 f1 (FuD d) n s := by
  induction n generalizing s with
  | zero =>
    have : ¬ FuD d s := fun k => h.2.2 (FuD_Ug d s k).1
    simp only [act, Tree.q, if_neg this]; grind
  | succ n ih =>
    by_cases hA : Att d s
    · have := (Tree.q_le (f := f0) (g := f1) (Fu := FuD d) (n+1) s).1
      simp only [act, if_pos hA]; grind
    · obtain ⟨t, z⟩ := s
      have g : ∀ ζ, Dv (orb 0 0 ζ t) (orb d 0 ζ t) → ((orb 0 0 ζ t).r = 0 → (Even (orb 0 0 ζ t).v ↔ Even (orb d 0 ζ t).v)) →
          Dv (orb 0 0 ζ (t+1)) (orb d 0 ζ (t+1)) := fun ζ k k2 => Dv.stp k (orb_r ..) (orb_r ..) k2
      have p0 : (orb 0 0 z t).r = 0 → (Even (orb 0 0 z t).v ↔ Even (orb d 0 z t).v) := by
        intro c; false_or_by_contra; rename_i q; exact hA ⟨c, h.1 ▸ c, q⟩
      have i0 := ih (f0 (t,z)) (g z h p0)
      have i1 := ih (f1 (t,z)) (g (z+p^t) h.shift (by
        intro c
        have e : z + p^t = z + p^t*1 := by grind
        have c0 : (orb 0 0 z t).r = 0 := by have := (orb_rmP 0 0 z t 1).1; rw [← e] at this; omega
        have c0' : (orb d 0 z t).r = 0 := h.1 ▸ c0
        rw [e, orb_free c0, orb_free c0']; simp only [flip, p0 c0]))
      simp only [act, if_neg hA, Tree.q]; grind
/-- **(a)** for d ≠ 0 the mean number of active times at level 0 is at least 1 (in the limit) -/
theorem Z_one (d : G) (hd : d ≠ 0) (e : Rat) (he : 0 < e) : ∃ m, 1 - e ≤ Z d m := by
  obtain ⟨n, hn⟩ := qr_lim d e he
  refine ⟨n, ?_⟩
  have a := at_least_one d n (0,0) ⟨rfl, rfl, fun k => hd (by simp only [orb] at k; grind)⟩
  have b := upper_bound d 1 n
  simp only [psum, h0_0] at b
  have := hn n (Nat.le_refl _); unfold qr at this; unfold A at b; grind
/-- there is an m beyond which the mean grows by at most e -/
theorem Z_sup (d : G) (e : Rat) (he : 0 < e) : ∃ m, ∀ n, Z d n ≤ Z d m + e := by
  false_or_by_contra; rename_i h
  have h : ∀ m, ∃ n, Z d m + e < Z d n := by
    intro m; false_or_by_contra; rename_i k
    exact h ⟨m, fun n => by false_or_by_contra; rename_i q; exact k ⟨n, by grind⟩⟩
  have k : ∀ i : Nat, ∃ m, (i:Rat)*e ≤ Z d m := by
    intro i; induction i with
    | zero => exact ⟨0, by have := (zz_bd d 0 (0,0)).1; unfold Z; grind⟩
    | succ i ih => obtain ⟨m, hm⟩ := ih; obtain ⟨n, hn⟩ := h m; exact ⟨n, by rw [ncs]; grind⟩
  obtain ⟨B, _, hB⟩ := Z_lim d
  obtain ⟨N, hN⟩ := natMag ((B:Rat)*e⁻¹)
  obtain ⟨m, hm⟩ := k (N+1)
  have a := mle hN (Rat.le_of_lt he); have b := inv_e he; have := hB m
  rw [Rat.mul_assoc, Rat.mul_comm e⁻¹, b] at a
  rw [ncs] at hm; grind
/-! ### An excursion lasts 6 digits on average: few excursions in too many digits are rare -/
theorem pp_mono {y : Rat} (h : 1 ≤ y) {n m : Nat} (l : n ≤ m) : pp y n ≤ pp y m := by
  rw [show m = n + (m-n) by omega, pp_add]
  have := mll (pp_ge1 h (m-n)) (Rat.le_of_lt (pp_pos (show 0 < y by grind) n)); grind
theorem pp_bern {v : Rat} (h : 0 ≤ v) (n : Nat) : 1 + (n:Rat)*v ≤ pp (1+v) n := by
  induction n with
  | zero => simp only [pp]; grind
  | succ n ih =>
    simp only [pp]; have := mll ih (show 0 ≤ 1+v by grind); rw [ncs]
    have := Rat.mul_nonneg (nc0 n) (Rat.mul_nonneg h h); grind
theorem pp_bern2 {v : Rat} (h : 0 ≤ v) (n : Nat) : (n:Rat)*((n:Rat)-1)*(v*v) ≤ 2*pp (1+v) n := by
  induction n with
  | zero => simp only [pp]; grind
  | succ n ih =>
    simp only [pp]; have b := mll (pp_bern h n) h; rw [ncs]
    have := mll ih h
    have hv := Rat.mul_nonneg h h
    have : 0 ≤ (n:Rat)*((n:Rat)-1)*(v*v) := by
      cases n with
      | zero => simp
      | succ n => rw [ncs]; have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (n:Rat)+1 by have := nc0 n; grind) (nc0 n)) hv; grind
    have := Rat.mul_nonneg this h; grind
theorem pp_inv {v : Rat} (h : 0 ≤ v) (n : Nat) : pp (1+v) n*(1 - (n:Rat)*v) ≤ 1 := by
  induction n with
  | zero => simp only [pp]; grind
  | succ n ih =>
    simp only [pp]; rw [ncs]
    have p := pp_pos (show 0 < 1+v by grind) n
    have := Rat.mul_nonneg (Rat.le_of_lt p) (Rat.mul_nonneg (nc0 n) (Rat.mul_nonneg h h))
    have := Rat.mul_nonneg (Rat.le_of_lt p) (Rat.mul_nonneg h h); grind
theorem pp_le1 {x : Rat} (h0 : 0 ≤ x) (h : x ≤ 1) (n : Nat) : 0 ≤ pp x n ∧ pp x n ≤ 1 := by
  induction n with
  | zero => simp only [pp]; grind
  | succ n ih => simp only [pp]; exact ⟨Rat.mul_nonneg h0 ih.1, by have := mle h ih.1; grind⟩
/-- fixed point of the generating function -/
theorem gen (y u : Rat) (hu : 0 ≤ u) (hy : y = 1+u) : ∃ x g1 g2, 0 < x ∧ x ≤ 1 ∧ x*y = 1 ∧ 2*g1 = x*(1+g2) ∧ 2*g2 = x*(g1+x*g1) ∧
    0 < g1 ∧ 0 < g2 ∧ (x*g2)*(1+6*u) ≤ 1 := by
  have y0 : 0 < y := by grind
  have xy := inv_e y0; have x0 : 0 < y⁻¹ := Rat.inv_pos.2 y0
  generalize y⁻¹ = x at *
  have uu := Rat.mul_nonneg hu hu; have uuu := Rat.mul_nonneg uu hu; have u4 := Rat.mul_nonneg uu uu
  have e0 : 0 < 4*(y*y*y) - y - 1 := by subst hy; grind
  have i := inv_e e0; have i0 := Rat.inv_pos.2 e0
  generalize (4*(y*y*y) - y - 1)⁻¹ = w at *
  have g20 : 0 < (y+1)*w := Rat.mul_pos (by grind) i0
  have hx1 : x ≤ 1 := by have := mle (show 1 ≤ y by grind) (Rat.le_of_lt x0); grind
  refine ⟨x, x*(1+(y+1)*w)/2, (y+1)*w, x0, hx1, by grind, by grind, ?_, ?_, g20, ?_⟩
  · -- y³ : 4 y³ g2 = (y+1)(1+g2)
    have c : 4*(y*y*y)*((y+1)*w) = (y+1)*(1+(y+1)*w) := by grind
    have d : 4*((y+1)*w) = (x*x*x)*((y+1)*(1+(y+1)*w)) := by
      rw [← c]; have : (x*x*x)*(4*(y*y*y)*((y+1)*w)) = (y*x)*(y*x)*(y*x)*(4*((y+1)*w)) := by grind
      rw [this, xy]; grind
    have e : (x*x*x)*((y+1)*(1+(y+1)*w)) = x*x*((y*x)+x)*(1+(y+1)*w) := by grind
    rw [e, xy] at d; grind
  · have := Rat.mul_pos x0 (show 0 < 1+(y+1)*w by grind); grind
  · have k : (y+1)*(1+6*u) ≤ y*(4*(y*y*y) - y - 1) := by subst hy; grind
    have k1 := mll k (Rat.le_of_lt (Rat.mul_pos x0 i0))
    have k2 : x*w*(y*(4*(y*y*y) - y - 1)) = (y*x)*((4*(y*y*y) - y - 1)*w) := by grind
    rw [k2, xy, i] at k1; grind
/-- **law of large numbers for the excursions**: J+1 active times in k ≤ (6 - 1/B) J digits are rare -/
theorem few_excursions (d : G) (B : Nat) (hB : 1 ≤ B) (e : Rat) (he : 0 < e) : ∃ J0, ∀ J, J0 ≤ J → ∀ k, B*k ≤ (6*B-1)*J → A d (J+1) k ≤ e*h0 J := by
  have hb : (1:Rat) ≤ (B:Rat) := by exact_mod_cast hB
  have hA : ((6*B-1:Nat):Rat) = 6*(B:Rat) - 1 := by
    have : ((6*B-1:Nat):Rat) + 1 = 6*(B:Rat) := by rw [← ncs, show 6*B-1+1 = 6*B by omega, Rat.natCast_mul]; rfl
    grind
  generalize hAe : 6*B-1 = a at *
  have hab : 0 < 12*((a:Rat)*(B:Rat)) := by have := Rat.mul_pos (show 0 < (a:Rat) by grind) (show 0 < (B:Rat) by grind); grind
  have v1 := inv_e hab; have v0 := Rat.inv_pos.2 hab
  generalize (12*((a:Rat)*(B:Rat)))⁻¹ = v at *
  have v0' := Rat.le_of_lt v0
  have y1 := pp_bern v0' B
  obtain ⟨x, g1, g2, x0, x1, xy, e1, e2, p1, p2, hφ⟩ := gen (pp (1+v) B) (pp (1+v) B - 1) (by have := Rat.mul_nonneg (nc0 B) v0'; grind) (by grind)
  have φ0 := Rat.mul_pos x0 p2
  have hφ2 : (x*g2)*(1+6*((B:Rat)*v)) ≤ 1 := by
    have := mll (show 1+6*((B:Rat)*v) ≤ 1+6*(pp (1+v) B - 1) by grind) (Rat.le_of_lt φ0); grind
  have θ0 := Rat.mul_pos (pp_pos (show 0 < 1+v by grind) a) φ0
  have hθ : (pp (1+v) a*(x*g2))*(1+v/2) ≤ 1 := by
    have i := pp_inv v0' a
    have av : (a:Rat)*v ≤ 1 := by
      have := mll hb (Rat.mul_nonneg (nc0 a) v0'); grind
    have q1 := mle hφ2 (Rat.mul_nonneg (Rat.le_of_lt (pp_pos (show 0 < 1+v by grind) a)) (show 0 ≤ 1 - (a:Rat)*v by grind))
    have : (1 - (a:Rat)*v)*(1+6*((B:Rat)*v)) = 1 + v/2 := by
      have : (1 - (a:Rat)*v)*(1+6*((B:Rat)*v)) = 1 + (6*(B:Rat) - (a:Rat))*v - (12*((a:Rat)*(B:Rat))*v)*v/2 := by grind
      rw [this, v1, hA]; grind
    rw [← this]; grind
  generalize hθe : pp (1+v) a*(x*g2) = θ at *
  have s0 : 0 < v/2 := by grind
  generalize v/2 = σ at *
  have sq := Rat.mul_pos he (Rat.mul_pos s0 s0)
  obtain ⟨N, hN⟩ := natMag (4*(e*(σ*σ))⁻¹)
  refine ⟨N+2, fun J hJ k hk => ?_⟩
  have m := act_few d x0 x1 xy e1 e2 p1 p2 J k (0,0)
  have : ge g1 g2 x (orb 0 0 (0,0).2 (0,0).1) (orb d 0 (0,0).2 (0,0).1) = 1 := by unfold ge; simp [orb]
  rw [this] at m
  have m2 : pp (pp (1+v) B) k ≤ pp (pp (1+v) a) J := by
    rw [← pp_mul, ← pp_mul]; exact pp_mono (by grind) hk
  have m3 := mle m2 (Rat.le_of_lt (pp_pos φ0 J))
  rw [← pp_mulb, hθe] at m3
  have t := (pp_le1 (Rat.le_of_lt (Rat.mul_pos θ0 (show 0 < 1+σ by grind))) hθ J).2
  rw [pp_mulb] at t
  have tp := pp_pos θ0 J
  have b2 := mll (pp_bern2 (Rat.le_of_lt s0) J) (Rat.le_of_lt tp)
  have hJ1 := nh0_ge J (by omega)
  have hN2 := mle hN (Rat.le_of_lt sq)
  rw [Rat.mul_assoc, Rat.mul_comm (e*(σ*σ))⁻¹, inv_e sq] at hN2
  have hJ' : (N:Rat)+2 ≤ (J:Rat) := by
    have : ((N+2:Nat):Rat) ≤ (J:Rat) := by exact_mod_cast hJ
    rw [Rat.natCast_add] at this; exact this
  have fin : pp θ J ≤ e*h0 J := by
    generalize pp θ J = W at *
    -- W J (J-1) σ² ≤ 2
    have c1 : W*((J:Rat)*((J:Rat)-1)*(σ*σ)) ≤ 2 := by grind
    false_or_by_contra; rename_i g
    have g : e*h0 J < W := by grind
    have n0 := nc0 N
    have jp : 0 < (J:Rat)*((J:Rat)-1)*(σ*σ) := Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) (Rat.mul_pos s0 s0)
    have g2 := Rat.mul_lt_mul_of_pos_right g jp
    have g3 := mle hJ1 (show 0 ≤ ((J:Rat)-1)*(e*(σ*σ)) from Rat.mul_nonneg (by grind) (Rat.le_of_lt sq))
    have g4 := mle (show (N:Rat)+1 ≤ (J:Rat)-1 by grind) (Rat.le_of_lt sq)
    grind
  unfold A; grind
end G

namespace G
open Classical
theorem Z_nn (d : G) (n : Nat) : 0 ≤ Z d n := (zz_bd d n _).1
theorem Z_mono (d : G) {n m : Nat} (h : n ≤ m) : Z d n ≤ Z d m := zz_mono d h _
/-- lower bound, uniform in n -/
theorem eventually_below (d : G) (m : Nat) (e : Rat) (he : 0 < e) : ∃ j1, 1 ≤ j1 ∧ ∀ j, j1 ≤ j → ∀ n, h0 j*(Z d m - e) ≤ A d (j+1) n + qr d n := by
  have z0 := Z_nn d m; have m0 := nc0 m
  have mz := Rat.mul_nonneg m0 z0
  have K0 : 0 < (m:Rat)*Z d m + 1 := by grind
  obtain ⟨j1, h1, hj⟩ := h0_lim (e*((m:Rat)*Z d m + 1)⁻¹) (Rat.mul_pos he (Rat.inv_pos.2 K0))
  refine ⟨j1, h1, fun j hj1 n => ?_⟩
  have b := lower_bound d j m n
  have hp := h0_pos j
  have c := mle (hj j hj1) (Rat.le_of_lt K0)
  rw [Rat.mul_assoc, Rat.mul_comm (((m:Rat)*Z d m + 1)⁻¹), inv_e K0] at c
  false_or_by_contra; rename_i g
  have hm := Rat.mul_nonneg (Rat.le_of_lt hp) m0
  have k := Rat.mul_lt_mul_of_pos_left (show A d (j+1) n + qr d n < h0 j*(Z d m - e) by grind) (show 0 < 1 + h0 j*(m:Rat) by grind)
  have k2 := Rat.mul_nonneg (Rat.le_of_lt hp) (Rat.mul_nonneg hm (Rat.le_of_lt he))
  have k3 := mll c (Rat.le_of_lt hp)
  have hh := Rat.mul_pos hp hp
  grind
theorem psum_lower {F G' : Nat → Rat} {B : Rat} (j1 L : Nat) (h1 : ∀ i, G' i - B ≤ F i) (h2 : ∀ i, j1 ≤ i → i < L → G' i ≤ F i)
    (l : Nat) (hl : j1 ≤ l) (hL : l ≤ L) : psum G' l - (j1:Rat)*B ≤ psum F l := by
  have k : ∀ l : Nat, psum G' l - (l:Rat)*B ≤ psum F l := by
    intro l; induction l with
    | zero => simp only [psum]; grind
    | succ l ih => simp only [psum]; have := h1 l; rw [ncs]; grind
  induction hl with
  | refl => exact k j1
  | @step l hl ih => simp only [psum]; have := h2 l hl (by omega); have := ih (by omega); grind
theorem psum_add_le {F : Nat → Rat} (hF : ∀ i, F (i+1) ≤ F i) (l w : Nat) :
    psum F l + (w:Rat)*F (l+w) ≤ psum F (l+w) ∧ psum F (l+w) ≤ psum F l + (w:Rat)*F l := by
  have an : ∀ i j, F (i+j) ≤ F i := by
    intro i j; induction j with
    | zero => exact Rat.le_refl
    | succ j ih => exact Rat.le_trans (hF _) ih
  induction w with
  | zero => simp; grind
  | succ w ih =>
    rw [show l+(w+1) = l+w+1 by omega]; simp only [psum]; rw [ncs]
    have a := mll (hF (l+w)) (nc0 w); have := hF (l+w); have := an l w; grind
theorem psum_scale (F : Nat → Rat) (c : Rat) (l : Nat) : psum (fun i => F i*c) l = psum F l*c := by
  induction l with
  | zero => simp only [psum]; grind
  | succ l ih => simp only [psum, ih]; grind
/-- upper bound (step 3) -/
theorem eventually_above (d : G) (e : Rat) (he : 0 < e) : ∃ L0, ∀ L, L0 ≤ L → ∃ n0, ∀ n, n0 ≤ n → A d (L+1) n ≤ h0 L*(Z d n + e) := by
  obtain ⟨B, hB1, hB⟩ := Z_lim d
  obtain ⟨K, hK⟩ := natMag (3*(B:Rat)*e⁻¹)
  have hK := mle hK (Rat.le_of_lt he)
  rw [Rat.mul_assoc, Rat.mul_comm e⁻¹, inv_e he] at hK
  have k0 := nc0 K
  have M0 : 0 < 36*((K:Rat)+1) := by grind
  have e10 := Rat.mul_pos he (Rat.inv_pos.2 M0)
  have e1e : e*(36*((K:Rat)+1))⁻¹*(36*((K:Rat)+1)) = e := by rw [Rat.mul_assoc, Rat.mul_comm (36*((K:Rat)+1))⁻¹, inv_e M0]; grind
  generalize e*(36*((K:Rat)+1))⁻¹ = e1 at *
  obtain ⟨m, hm⟩ := Z_sup d e1 e10
  obtain ⟨j1, hj1, hs⟩ := eventually_below d m e1 e10
  obtain ⟨R, hR⟩ := natMag (6*((K:Rat)+1)*((j1:Rat)*(B:Rat))*e⁻¹)
  have hR := mle hR (Rat.le_of_lt he)
  rw [Rat.mul_assoc _ e⁻¹, Rat.mul_comm e⁻¹, inv_e he] at hR
  refine ⟨4*(R*R) + 2*j1 + K + 1, fun L hL => ?_⟩
  have hLp := h0_pos L
  obtain ⟨n0, hq⟩ := qr_lim d (e1*h0 L) (Rat.mul_pos e10 hLp)
  refine ⟨n0, fun n hn => ?_⟩
  have hq := hq n hn
  -- w = L/(K+1)
  obtain ⟨w, l, rfl, w1, wK, wK2⟩ : ∃ w l, L = l + w ∧ 1 ≤ w ∧ w*K ≤ l ∧ l + w ≤ 2*(w*(K+1)) := by
    have a := Nat.div_add_mod L (K+1); have b := Nat.mod_lt L (show K+1 > 0 by omega)
    have c : 1 ≤ L/(K+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    generalize L/(K+1) = w at *; generalize L%(K+1) = r at *
    have d1 := Nat.mul_le_mul_right (K+1) c
    have d2 : (K+1)*w = w*(K+1) := Nat.mul_comm _ _
    have d3 : w*(K+1) = w*K + w := by rw [Nat.mul_add, Nat.mul_one]
    exact ⟨w, L - w, by omega, c, by omega, by omega⟩
  have hl : j1 ≤ l := by
    by_cases hK0 : K = 0
    · subst hK0; simp at hK
      have : (1:Rat) ≤ (B:Rat) := by exact_mod_cast hB1
      grind
    · have := Nat.mul_le_mul_left w (show 1 ≤ K by omega); omega
  have zn := Z_nn d n
  have B0 := nc0 B
  have anti : ∀ i, act d (i+1+1) n (0,0) ≤ act d (i+1) n (0,0) := fun i => act_mono d (i+1) n _
  have s1 := (psum_add_le (F := fun i => A d (i+1) n) anti l w).1
  have s2 := upper_bound d (l+w) n
  have s3 := psum_lower (F := fun i => A d (i+1) n) (G' := fun i => h0 i*(Z d n - 3*e1)) (B := (B:Rat)) j1 (l+w)
    (fun i => by
      have a := (act_bd d (i+1) n (0,0)).1
      have b := h0_bd i; have c := hB n
      have := mle b.2 zn; have := Rat.mul_nonneg b.1 (Rat.le_of_lt e10); unfold A; grind)
    (fun i h1 h2 => by
      have a := hs i h1 n
      have b := mll (h0_anti (show i ≤ l+w by omega)) (Rat.le_of_lt e10)
      have c := mll (hm n) (h0_bd i).1; grind)
    l hl (by omega)
  rw [psum_scale] at s3
  have s4 := (psum_add_le (F := h0) (fun i => h0_anti (Nat.le_succ i)) l w).2
  have s5 := mle s4 zn
  have s6 := nh0_mono (show l ≤ l+w by omega)
  have s7 := psum_h0 l
  have wp : (1:Rat) ≤ (w:Rat) := by exact_mod_cast w1
  have wKr : (w:Rat)*(K:Rat) ≤ (l:Rat) := by exact_mod_cast wK
  have wK2r : (l:Rat)+(w:Rat) ≤ 2*((w:Rat)*((K:Rat)+1)) := by rw [← ncs]; exact_mod_cast wK2
  rw [Rat.natCast_add] at s6
  have hc := cq_ge (l+w) (by omega)
  have hLR : 4*((R:Rat)*(R:Rat)) ≤ ((l+w:Nat):Rat) := by exact_mod_cast (show 4*(R*R) ≤ l+w by omega)
  have T3 : (R:Rat) ≤ ((l+w:Nat):Rat)*h0 (l+w) := by
    refine lesq (Rat.mul_nonneg (nc0 _) (Rat.le_of_lt hLp)) ?_
    unfold cq at hc
    have := mll hc (nc0 (l+w)); grind
  rw [Rat.natCast_add] at T3
  generalize h0 (l+w) = H at *; generalize hhl : h0 l = Hl at *
  have Hl0 : 0 < Hl := hhl ▸ h0_pos l
  -- first piece
  have P1 : (K:Rat)*(Hl - H) ≤ H := by
    have a : (l:Rat)*(Hl - H) ≤ (w:Rat)*H := by grind
    by_cases g : 0 ≤ Hl - H
    · have b := mle wKr g
      false_or_by_contra; rename_i q
      have := Rat.mul_lt_mul_of_pos_left (show H < (K:Rat)*(Hl-H) by grind) (show 0 < (w:Rat) by grind); grind
    · have := mll (show Hl - H ≤ 0 by grind) k0; grind
  have P1' : (Hl - H)*Z d n ≤ H*(e/3) := by
    by_cases g : 0 ≤ Hl - H
    · have a := mll (hB n) g
      have b := mll hK g
      have c := mle P1 (Rat.le_of_lt he); grind
    · have := mle (show Hl - H ≤ 0 by grind) zn; have := Rat.mul_pos hLp he; grind
  have P2 : 6*e1*(((l:Rat)+(w:Rat))*H) ≤ (w:Rat)*(H*(e/3)) := by
    have a := mll wK2r (Rat.le_of_lt (Rat.mul_pos e10 hLp)); rw [← e1e]; grind
  have P3 : (j1:Rat)*(B:Rat) ≤ (w:Rat)*(H*(e/3)) := by
    have a := mle T3 (Rat.le_of_lt he)
    have b := mle wK2r (Rat.le_of_lt (Rat.mul_pos hLp he))
    have c : 6*((K:Rat)+1)*((j1:Rat)*(B:Rat)) ≤ 6*((K:Rat)+1)*((w:Rat)*(H*(e/3))) := by grind
    false_or_by_contra; rename_i q
    have := Rat.mul_lt_mul_of_pos_left (show (w:Rat)*(H*(e/3)) < (j1:Rat)*(B:Rat) by grind) (show 0 < 6*((K:Rat)+1) by grind); grind
  have P1w := mll P1' (show 0 ≤ (w:Rat) by grind)
  have s8 := mll s6 (Rat.le_of_lt e10)
  rw [s7] at s3 s5
  have tot : (w:Rat)*A d (l+w+1) n ≤ (w:Rat)*(H*(Z d n + e)) := by grind
  false_or_by_contra; rename_i q
  have := Rat.mul_lt_mul_of_pos_left (show H*(Z d n + e) < A d (l+w+1) n by grind) (show 0 < (w:Rat) by grind); grind
/-- **(b)** √(πn)·P(N > n) → E[Z], written without real limits: h(j) = C(2j,j)/4^j ~ 1/√(πj) -/
theorem tail_bound (d : G) (e : Rat) (he : 0 < e) : ∃ j0, ∀ j, j0 ≤ j → ∃ n0, ∀ n, n0 ≤ n →
    h0 j*(Z d n - e) ≤ A d (j+1) n ∧ A d (j+1) n ≤ h0 j*(Z d n + e) := by
  obtain ⟨L0, h1⟩ := eventually_above d e he
  obtain ⟨m, hm⟩ := Z_sup d (e/3) (by grind)
  obtain ⟨j1, _, h2⟩ := eventually_below d m (e/3) (by grind)
  refine ⟨L0 + j1, fun j hj => ?_⟩
  obtain ⟨n1, h1⟩ := h1 j (by omega)
  obtain ⟨n2, h3⟩ := qr_lim d (h0 j*(e/3)) (Rat.mul_pos (h0_pos j) (by grind))
  refine ⟨n1+n2, fun n hn => ⟨?_, h1 n (by omega)⟩⟩
  have a := h2 j (by omega) n; have b := h3 n (by omega)
  have c := mll (hm n) (Rat.le_of_lt (h0_pos j)); grind
/-- **(c)** liminf k(1-f_k)² ≥ 6 c(n0) Z(m)², c(n) = n h(n)² increasing to 1/π -/
theorem constant_bound (d : G) (m n0 : Nat) (hn0 : 1 ≤ n0) (ρ : Rat) (hρ : ρ < 6*cq n0*(Z d m*Z d m)) :
    ∃ k0, ∀ k : Nat, k0 ≤ k → ρ ≤ (k:Rat)*(qr d k*qr d k) := by
  have z0 := Z_nn d m
  have c0 := cq_ge n0 hn0
  generalize hζ : Z d m = ζ at *
  by_cases hz : ζ = 0
  · refine ⟨0, fun k _ => ?_⟩
    have := Rat.mul_nonneg (nc0 k) (Rat.mul_nonneg (qr_bd d k).1 (qr_bd d k).1)
    rw [hz] at hρ; grind
  have zp : 0 < ζ := by grind
  have zz' := Rat.mul_pos zp zp
  have cz := Rat.mul_pos (show 0 < cq n0 by grind) zz'
  have czz := Rat.mul_pos (show 0 < cq n0 by grind) zp
  -- choice of ε = 1/B
  have D0 : 0 < cq n0*(7*(ζ*ζ) + 24*ζ) := by grind
  have gap : 0 < 6*cq n0*(ζ*ζ) - ρ := by grind
  obtain ⟨B1, hB1⟩ := natMag (cq n0*(7*(ζ*ζ) + 24*ζ)*(6*cq n0*(ζ*ζ) - ρ)⁻¹)
  have hB1 := mle hB1 (Rat.le_of_lt gap)
  rw [Rat.mul_assoc _ (6*cq n0*(ζ*ζ) - ρ)⁻¹, Rat.mul_comm (6*cq n0*(ζ*ζ) - ρ)⁻¹, inv_e gap] at hB1
  obtain ⟨B2, hB2⟩ := natMag (2*ζ⁻¹)
  have hB2 := mle hB2 (Rat.le_of_lt zp)
  rw [Rat.mul_assoc, Rat.mul_comm ζ⁻¹, inv_e zp] at hB2
  obtain ⟨B, hB, hb1, hb2⟩ : ∃ B : Nat, 1 ≤ B ∧ (B1:Rat) ≤ (B:Rat) ∧ (B2:Rat) ≤ (B:Rat) :=
    ⟨B1+B2+1, by omega, by exact_mod_cast (show B1 ≤ B1+B2+1 by omega), by exact_mod_cast (show B2 ≤ B1+B2+1 by omega)⟩
  have hb : (1:Rat) ≤ (B:Rat) := by exact_mod_cast hB
  have ie := inv_e (show (0:Rat) < (B:Rat) by grind); have i0 := Rat.inv_pos.2 (show (0:Rat) < (B:Rat) by grind)
  generalize hE : ((B:Rat))⁻¹ = E at *
  have E1 : E ≤ 1 := by have := mle hb (Rat.le_of_lt i0); grind
  have g1 : cq n0*(7*(ζ*ζ) + 24*ζ)*E ≤ 6*cq n0*(ζ*ζ) - ρ := by
    have := mle (Rat.le_trans hB1 (mle hb1 (Rat.le_of_lt gap))) (Rat.le_of_lt i0)
    have e : (B:Rat)*(6*cq n0*(ζ*ζ) - ρ)*E = ((B:Rat)*E)*(6*cq n0*(ζ*ζ) - ρ) := by grind
    rw [e, ie] at this; grind
  have g2 : 2*E ≤ ζ := by
    have := mle (Rat.le_trans hB2 (mle hb2 (Rat.le_of_lt zp))) (Rat.le_of_lt i0)
    have e : (B:Rat)*ζ*E = ((B:Rat)*E)*ζ := by grind
    rw [e, ie] at this; grind
  obtain ⟨J0, hJ0⟩ := few_excursions d B hB E i0
  obtain ⟨J1, hJ1, hs⟩ := eventually_below d m E i0
  -- k large: J = B k/(6B-1) + 1
  refine ⟨6*(J0+J1+n0+B), fun k hk => ?_⟩
  obtain ⟨J, hJa, hJb, hJc⟩ : ∃ J, B*k ≤ (6*B-1)*J ∧ (6*B-1)*(J-1) ≤ B*k ∧ J0+J1+n0+B ≤ J := by
    have a := Nat.div_add_mod (B*k) (6*B-1); have b := Nat.mod_lt (B*k) (show 6*B-1 > 0 by omega)
    refine ⟨B*k/(6*B-1) + 1, ?_, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · simp; omega
    · have : J0+J1+n0+B ≤ B*k/(6*B-1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have h1 := Nat.mul_le_mul_left B hk
        have h2 := Nat.mul_le_mul_left (J0+J1+n0+B) (show 6*B-1 ≤ 6*B by omega)
        have h3 : (J0+J1+n0+B)*(6*B) = B*(6*(J0+J1+n0+B)) := by rw [Nat.mul_comm, Nat.mul_comm 6 B, Nat.mul_assoc]
        omega
      omega
  have a1 := hJ0 J (by omega) k hJa
  have a2 := hs J (by omega) k
  rw [hζ] at a2
  have hp := h0_pos J
  have a3 : h0 J*(ζ - 2*E) ≤ qr d k := by grind
  have a4 := sqle (Rat.mul_nonneg (Rat.le_of_lt hp) (show 0 ≤ ζ - 2*E by grind)) a3
  have c1 := cq_mono (show n0 ≤ J by omega)
  -- k B ≥ (6B-1)(J-1)
  have hJ1 : ((J-1:Nat):Rat) = (J:Rat) - 1 := by
    have : ((J-1:Nat):Rat) + 1 = (J:Rat) := by rw [← ncs]; congr 1; omega
    grind
  have hA : ((6*B-1:Nat):Rat) = 6*(B:Rat) - 1 := by
    have : ((6*B-1:Nat):Rat) + 1 = 6*(B:Rat) := by rw [← ncs, show 6*B-1+1 = 6*B by omega, Rat.natCast_mul]; rfl
    grind
  have k1 : (6*(B:Rat)-1)*((J:Rat)-1) ≤ (B:Rat)*(k:Rat) := by rw [← hA, ← hJ1]; exact_mod_cast hJb
  have k2 : (6-E)*((J:Rat)-1) ≤ (k:Rat) := by
    have := mle k1 (Rat.le_of_lt i0)
    have e1 : (6*(B:Rat)-1)*((J:Rat)-1)*E = (6*((B:Rat)*E) - E)*((J:Rat)-1) := by grind
    have e2 : (B:Rat)*(k:Rat)*E = ((B:Rat)*E)*(k:Rat) := by grind
    rw [e1, e2, ie] at this; grind
  have k3 : (1-E)*(J:Rat) ≤ (J:Rat)-1 := by
    have : (B:Rat) ≤ (J:Rat) := by exact_mod_cast (show B ≤ J by omega)
    have := mle this (Rat.le_of_lt i0); rw [ie] at this; grind
  have k4 := mll k3 (show 0 ≤ 6-E by grind)
  have s0 : 0 ≤ (ζ-2*E)*(ζ-2*E) := Rat.mul_nonneg (by grind) (by grind)
  have hh := Rat.le_of_lt (Rat.mul_pos hp hp)
  have r1 := mll a4 (nc0 k)
  have r2 := mle (Rat.le_trans k4 k2) (Rat.mul_nonneg hh s0)
  have r3 := mll (mle c1 s0) (Rat.mul_nonneg (show 0 ≤ 6-E by grind) (show 0 ≤ 1-E by grind))
  unfold cq at r3
  have r4 : (6-E)*(1-E)*(cq n0*((ζ-2*E)*(ζ-2*E))) ≤ (k:Rat)*(qr d k*qr d k) := by unfold cq; grind
  refine Rat.le_trans ?_ r4
  generalize cq n0 = c at *
  have Ez := Rat.mul_pos i0 zp
  have EE := Rat.mul_pos i0 i0
  have q1 : ζ*ζ - 4*(E*ζ) ≤ (ζ-2*E)*(ζ-2*E) := by grind
  have q2 : 6 - 7*E ≤ (6-E)*(1-E) := by grind
  have q3 := mll q1 (Rat.mul_nonneg (show 0 ≤ 6-E by grind) (show 0 ≤ 1-E by grind))
  have q4 : 6*(ζ*ζ) - (7*(ζ*ζ)+24*ζ)*E ≤ (6-E)*(1-E)*(ζ*ζ - 4*(E*ζ)) := by
    have t1 := Rat.mul_nonneg (Rat.le_of_lt EE) (Rat.le_of_lt zz')
    have t2 := Rat.mul_nonneg (Rat.le_of_lt EE) (show 0 ≤ (7-E)*ζ from Rat.mul_nonneg (by grind) (by grind))
    grind
  have q5 := mll (Rat.le_trans q4 q3) (show 0 ≤ c by grind)
  grind
end G

namespace G
open Classical
/-! ### Renewal: at level 0, when the gap is a unit, the history starts afresh -/
/-- mean over the first n digits -/
def Av : Nat → (G → Rat) → Rat
  | 0, F => F 0
  | n+1, F => (Av n (fun x => F (p*x)) + Av n (fun x => F (1+p*x)))/2
theorem Av_ext (n : Nat) {F F' : G → Rat} (h : ∀ x, F x = F' x) : Av n F = Av n F' := by rw [show F = F' from funext h]
theorem Av_cost (n : Nat) (c : Rat) (F : G → Rat) : Av n (fun x => c + F x) = c + Av n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [Av]; rw [ih (fun x => F (p*x)), ih (fun x => F (1+p*x))]; grind
theorem even_two (v : G) : (∃ a, v = p*a) ∨ ∃ a, v = 1+p*a := by
  by_cases h : Even v
  · exact .inl ((even_iff v).1 h)
  · right
    have : Even (v - 1) := by unfold Even at *; simp; omega
    obtain ⟨a, ha⟩ := (even_iff _).1 this
    exact ⟨a, by rw [← ha]; grind⟩
/-- the mean does not change under an invertible affine substitution -/
theorem Av_aff (n : Nat) (F : G → Rat) (hF : ∀ x y, F (x + p^n*y) = F x) (v w : G) (hw : ¬ Even w) :
    Av n (fun x => F (v+w*x)) = Av n F := by
  induction n generalizing F v with
  | zero => simp only [Av]; have := hF 0 (v+w*0); rw [← this]; congr 1; grind
  | succ n ih =>
    have h0 : ∀ x y, F (p*(x + p^n*y)) = F (p*x) := fun x y => by
      rw [show p*(x + p^n*y) = p*x + p^(n+1)*y by grind]; exact hF _ _
    have h1 : ∀ x y, F (1+p*(x + p^n*y)) = F (1+p*x) := fun x y => by
      rw [show 1+p*(x + p^n*y) = (1+p*x) + p^(n+1)*y by grind]; exact hF _ _
    simp only [Av]
    have i0 := ih (fun x => F (p*x)) h0; have i1 := ih (fun x => F (1+p*x)) h1
    obtain ⟨b, hb⟩ : ∃ b, w = 1 + p*b := by
      rcases even_two w with ⟨b, hb⟩ | hb
      · exact absurd ((even_iff w).2 ⟨b, hb⟩) hw
      · exact hb
    have p2 : (2:G) = p*(1-⟨0,1⟩) := by decide
    rcases even_two v with ⟨a, ha⟩ | ⟨a, ha⟩
    · have e0 := i0 a; have e1 := i1 (a+b)
      rw [← e0, ← e1]; congr 2
      · exact Av_ext n fun x => by congr 1; rw [ha]; grind
      · exact Av_ext n fun x => by congr 1; rw [ha]; grind
    · have e0 := i0 (a+b+(1-⟨0,1⟩)); have e1 := i1 a
      rw [← e0, ← e1, Rat.add_comm]; congr 2
      · exact Av_ext n fun x => by congr 1; rw [ha]; grind
      · exact Av_ext n fun x => by congr 1; rw [ha]; grind
/-- active at level 0, written on the states -/
def At0 (o o' : Orb) : Prop := o.r = 0 ∧ o'.r = 0 ∧ ¬ (Even o.v ↔ Even o'.v) ∧ o.m = o'.m
theorem Att0_At0 (d : G) (s : Nat × G) : Att0 d s ↔ At0 (orb 0 0 s.2 s.1) (orb d 0 s.2 s.1) := by
  unfold Att0 Att At0; grind
/-- how many active times at level 0 in the first n steps -/
noncomputable def Kc : Nat → Orb → Orb → Rat
  | 0, _, _ => 0
  | n+1, o, o' => (if At0 o o' then 1 else 0) + Kc n (stp o) (stp o')
theorem flips {v : G} (m : Nat) (x : G) : Even (v + 3^m*x) ↔ (Even v ↔ Even x) := by
  have h3 : ¬ Even ((3:G)^m) := by have := (flip (v := 0) m); rw [show (0:G)+3^m*1 = 3^m by grind] at this; rw [this]; decide
  have mu : ∀ a b : G, Even (a*b) ↔ (Even a ∨ Even b) := by
    intro a b
    constructor
    · intro h; false_or_by_contra; rename_i k
      have ka : ¬ Even a := fun q => k (.inl q)
      have kb : ¬ Even b := fun q => k (.inr q)
      rcases even_two a with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ka ((even_iff _).2 ⟨x, hx⟩)
      rcases even_two b with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact kb ((even_iff _).2 ⟨y, hy⟩)
      obtain ⟨c, hc⟩ := (even_iff _).1 h
      have : Even 1 := (even_iff _).2 ⟨c - x - y - p*x*y, by rw [hx, hy] at hc; grind⟩
      revert this; decide
    · rintro (h | h)
      · obtain ⟨x, hx⟩ := (even_iff _).1 h; exact (even_iff _).2 ⟨x*b, by rw [hx]; grind⟩
      · obtain ⟨x, hx⟩ := (even_iff _).1 h; exact (even_iff _).2 ⟨a*x, by rw [hx]; grind⟩
  have := mu (3^m) x
  generalize (3:G)^m*x = y at *
  unfold Even at *; simp at *; omega
theorem At0_sh (d : G) (t : Nat) (z x : G) : At0 (orb 0 0 (z+p^t*x) t) (orb d 0 (z+p^t*x) t) ↔ At0 (orb 0 0 z t) (orb d 0 z t) := by
  have s := orb_rmP 0 0 z t x; have s' := orb_rmP d 0 z t x
  unfold At0; rw [s.1, s'.1, s.2.1, s'.2.1]
  by_cases h : (orb 0 0 z t).r = 0
  · by_cases h' : (orb d 0 z t).r = 0
    · rw [orb_free h, orb_free h']; simp only [flips]; grind
    · simp [h']
  · simp [h]
theorem zz_Av (d : G) (n t : Nat) (z : G) : zz d n (t, z) = Av n (fun x => Kc n (orb 0 0 (z+p^t*x) t) (orb d 0 (z+p^t*x) t)) := by
  induction n generalizing t z with
  | zero => rfl
  | succ n ih =>
    have e : (fun x => Kc (n+1) (orb 0 0 (z+p^t*x) t) (orb d 0 (z+p^t*x) t)) =
        fun x => (if At0 (orb 0 0 z t) (orb d 0 z t) then (1:Rat) else 0) + Kc n (orb 0 0 (z+p^t*x) (t+1)) (orb d 0 (z+p^t*x) (t+1)) := by
      funext x; simp only [Kc, At0_sh, orb]
    rw [e, Av_cost]; simp only [zz, Av, Att0_At0]
    congr 2
    simp only [f0, f1, ih]
    congr 1
    · exact Av_ext n fun x => by rw [show z + p^(t+1)*x = z + p^t*(p*x) by grind]
    · exact Av_ext n fun x => by rw [show z + p^t + p^(t+1)*x = z + p^t*(1+p*x) by grind]
theorem Kc_per (d : G) (n t : Nat) (z y : G) : Kc n (orb 0 0 (z+p^(t+n)*y) t) (orb d 0 (z+p^(t+n)*y) t) = Kc n (orb 0 0 z t) (orb d 0 z t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [Kc]
    have h := At0_sh d t z (p^(n+1)*y)
    rw [show p^t*(p^(n+1)*y) = p^(t+(n+1))*y by rw [show p^(t+(n+1)) = p^t*p^(n+1) from Lean.Grind.Semiring.pow_add ..]; grind] at h
    have i := ih (t+1); rw [show t+1+n = t+(n+1) by omega] at i
    simp only [orb] at i; rw [i]; simp only [h]
theorem Kc_sim (n a : Nat) {o1 o2 o1' o2' : Orb} (h1 : Sim a o1 o1') (h2 : Sim a o2 o2') : Kc n o1 o2 = Kc n o1' o2' := by
  induction n generalizing o1 o2 o1' o2' with
  | zero => rfl
  | succ n ih =>
    simp only [Kc]; rw [ih h1.stp h2.stp]
    have : At0 o1 o2 ↔ At0 o1' o2' := by
      unfold At0; rw [h1.1, h1.2.1, h2.1, h2.2.1, h1.2.2, h2.2.2]; simp only [Nat.add_left_cancel_iff]
    simp only [this]
/-- **renewal**: from a node with both orbits free and at level 0 only the gap c matters -/
theorem renewal (d : G) (n t : Nat) (z : G) (h : (orb 0 0 z t).r = 0) (h' : (orb d 0 z t).r = 0) (hm : (orb 0 0 z t).m = (orb d 0 z t).m) :
    zz d n (t, z) = Z ((orb d 0 z t).v - (orb 0 0 z t).v) n := by
  unfold Z; rw [zz_Av, zz_Av]
  generalize hc : (orb d 0 z t).v - (orb 0 0 z t).v = c
  have a := Av_aff n (fun x => Kc n (orb 0 0 (0+p^0*x) 0) (orb c 0 (0+p^0*x) 0)) (fun x y => by
    have := Kc_per c n 0 x y
    rw [Nat.zero_add] at this
    simp only [show ∀ x : G, 0+p^0*x = x from fun x => by grind]; exact this) (orb 0 0 z t).v (3^(orb 0 0 z t).m) (by
      have := (flips (v := 0) (orb 0 0 z t).m 1); rw [show (0:G)+3^(orb 0 0 z t).m*1 = 3^(orb 0 0 z t).m by grind] at this; rw [this]; decide)
  rw [← a]
  refine Av_ext n fun x => ?_
  rw [orb_free h, orb_free h', ← hm]
  refine Kc_sim n (orb 0 0 z t).m ⟨?_, rfl, rfl⟩ ⟨?_, rfl, rfl⟩
  · simp only [orb]; grind
  · simp only [orb]; rw [← hc]; grind
/-! rotation symmetry -/
theorem isU_per {e f : G} (h : IsU e) (h' : IsU f) : IsU (e*f) := by
  rcases h with h|h|h|h <;> rcases h' with h'|h'|h'|h' <;> subst h <;> subst h' <;> decide
theorem u_rot {e : G} (he : IsU e) (v : G) (hv : ¬ Even v) : u (e*v) = e*u v ∧ ¬ Even (e*v) := by
  obtain ⟨t, ht⟩ := odd_form v hv
  have k : e*v = e*u v + p^3*(e*t) := by rw [show e*u v + p^3*(e*t) = e*(u v + p^3*t) by grind, ← ht]
  rw [k]; exact ⟨u_spec _ (isU_per he (u_isU v)), odd_not _ (isU_per he (u_isU v))⟩
theorem even_rot {e : G} (he : IsU e) (v : G) : Even (e*v) ↔ Even v := by
  constructor
  · intro h; false_or_by_contra; rename_i k; exact (u_rot he v k).2 h
  · intro h; obtain ⟨a, ha⟩ := (even_iff _).1 h; exact (even_iff _).2 ⟨e*a, by rw [ha]; grind⟩
def Rot (e : G) (o o' : Orb) : Prop := o'.v = e*o.v ∧ o'.r = o.r ∧ o'.m = o.m
theorem Rot.stp {e : G} (he : IsU e) {o o' : Orb} (h : Rot e o o') (b : Ben o) : Rot e (stp o) (stp o') := by
  obtain ⟨v, r, m, P⟩ := o; obtain ⟨v', r', m', P'⟩ := o'
  obtain ⟨h1, h2, h3⟩ := h; unfold Ben at b; simp only at *; subst h1 h2 h3
  rcases b with rfl | ⟨rfl, b⟩ | ⟨rfl, b⟩
  · by_cases hv : Even v
    · have hv' := (even_rot he v).2 hv; simp only [G.stp, hv, hv', if_true]
      refine ⟨?_, rfl, rfl⟩
      obtain ⟨a, rfl⟩ := (even_iff _).1 hv
      simp only; rw [show e*(p*a) = p*(e*a) by grind, dim_p, dim_p]
    · have hv' := fun k => hv ((even_rot he v).1 k); simp only [G.stp, if_true]; rw [if_neg hv, if_neg hv']
      exact ⟨rfl, rfl, rfl⟩
  · refine ⟨?_, rfl, rfl⟩
    show half3 (e*v) = e*half3 v
    obtain ⟨t, ht⟩ := odd_form v b
    have k : e*v = e*u v + p^3*(e*t) := by rw [show e*u v + p^3*(e*t) = e*(u v + p^3*t) by grind, ← ht]
    rw [k, half3_eq _ (isU_per he (u_isU v))]
    have := half3_eq t (u_isU v); rw [← ht] at this; rw [this]; grind
  · exact ⟨rfl, rfl, rfl⟩
theorem Kc_rot {e : G} (he : IsU e) (a b z y : G) (n t : Nat) (h1 : Rot e (orb a 0 z t) (orb 0 0 y t)) (h2 : Rot e (orb b 0 z t) (orb e 0 y t)) :
    Kc n (orb a 0 z t) (orb b 0 z t) = Kc n (orb 0 0 y t) (orb e 0 y t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [Kc]
    have i := ih (t+1) (h1.stp he (orb_r ..)) (h2.stp he (orb_r ..))
    simp only [orb] at i; rw [i]
    have : At0 (orb a 0 z t) (orb b 0 z t) ↔ At0 (orb 0 0 y t) (orb e 0 y t) := by
      unfold At0; rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, even_rot he, even_rot he]
    simp only [this]
theorem Z_unit {e : G} (he : IsU e) (n : Nat) : Z e n = Z 1 n := by
  unfold Z; rw [zz_Av, zz_Av]
  have a := Av_aff n (fun x => Kc n (orb 0 0 (0+p^0*x) 0) (orb e 0 (0+p^0*x) 0)) (fun x y => by
    have := Kc_per e n 0 x y
    rw [Nat.zero_add] at this
    simp only [show ∀ x : G, 0+p^0*x = x from fun x => by grind]; exact this) 0 e (by
      rcases he with h|h|h|h <;> subst h <;> decide)
  rw [← a]
  refine Av_ext n fun x => (Kc_rot he 0 1 (0+p^0*x) (0+p^0*(0+e*x)) n 0 ⟨?_, rfl, rfl⟩ ⟨?_, rfl, rfl⟩).symm <;> simp only [orb] <;> grind
/-- proportion of the paths that within M digits are at level 0 with a unit as gap -/
noncomputable def Ri (d : G) : Nat → Nat × G → Rat
  | 0, _ => 0
  | n+1, s => if (orb 0 0 s.2 s.1).r = 0 ∧ (orb d 0 s.2 s.1).r = 0 ∧ (orb 0 0 s.2 s.1).m = (orb d 0 s.2 s.1).m ∧ IsU ((orb d 0 s.2 s.1).v - (orb 0 0 s.2 s.1).v)
      then 1 else (Ri d n (f0 s) + Ri d n (f1 s))/2
theorem Ri_nn (d : G) (n : Nat) (s : Nat × G) : 0 ≤ Ri d n s := by
  induction n generalizing s with
  | zero => exact Rat.le_refl
  | succ n ih => simp only [Ri]; have := ih (f0 s); have := ih (f1 s); split <;> grind
theorem Ri_lower (d : G) (n M : Nat) (s : Nat × G) : Ri d M s*Z 1 n ≤ zz d (n+M) s := by
  have z0 := Z_nn 1 n
  induction M generalizing s with
  | zero => simp only [Ri]; have := (zz_bd d (n+0) s).1; grind
  | succ M ih =>
    simp only [Ri]; split
    · rename_i h
      have r := renewal d (n+(M+1)) s.1 s.2 h.1 h.2.1 h.2.2.1
      rw [show s = (s.1, s.2) from rfl, r, Z_unit h.2.2.2]
      have := Z_mono 1 (show n ≤ n+(M+1) by omega); grind
    · have := ih (f0 s); have := ih (f1 s)
      rw [show n+(M+1) = n+M+1 by omega]; simp only [zz]; split <;> grind
/-- proportion of returns after time 0, starting from z and z+1 -/
noncomputable def Pr (M : Nat) : Rat := (Ri 1 M (f0 (0,0)) + Ri 1 M (f1 (0,0)))/2
/-- E_1[Z] ≥ 1/(1-P) -/
theorem Z_renewal (M : Nat) (ζ : Rat) (hζ : 0 ≤ ζ) (h : ζ*(1 - Pr M) < 1) (hP : Pr M ≤ 1) : ∃ m, ζ ≤ Z 1 m := by
  obtain ⟨m, hm⟩ := Z_sup 1 ((1 - ζ*(1 - Pr M))/2) (by grind)
  refine ⟨m, ?_⟩
  have a : 1 + Pr M*Z 1 m ≤ Z 1 (m+M+1) := by
    have h0 := Ri_lower 1 m M (f0 (0,0)); have h1 := Ri_lower 1 m M (f1 (0,0))
    have : Att0 1 (0,0) := by rw [Att0_At0]; unfold At0; simp only [orb]; decide
    unfold Z at *; simp only [zz, if_pos this]; unfold Pr; grind
  have b := hm (m+M+1)
  false_or_by_contra; rename_i g
  have := mle (show Z 1 m ≤ ζ by grind) (show 0 ≤ 1 - Pr M by grind)
  by_cases q : 1 - Pr M = 0
  · grind
  · have := Rat.mul_lt_mul_of_pos_right (show Z 1 m < ζ by grind) (show 0 < 1 - Pr M by grind); grind
end G

/-! ### The count for d = 1, made by the Lean kernel with natural numbers only -/
namespace G
def frN {α : Type} (x : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) x
noncomputable def cr {α : Type} (r : Nat) (x y z : α) : α := Nat.rec (motive := fun _ => α) x (fun k _ => Nat.rec (motive := fun _ => α) y (fun _ _ => z) k) r
noncomputable def bb {α : Type} (b : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x b
noncomputable def pas1 {α : Type} (A B r m : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  cr r
    (bb (Nat.beq (Nat.mod (Nat.add A B) 2) 0)
      (frN (Nat.div (Nat.add A B) 2) fun A' => frN (Nat.div (Nat.sub (Nat.add B 2097152) A) 2) fun B' => k A' B' 0 m)
      (frN (Nat.succ m) fun m' => k A B 2 m'))
    (frN (Nat.div (Nat.sub (Nat.add (Nat.mul 3 B) 4194305) (Nat.mul 3 A)) 4) fun A' =>
     frN (Nat.div (Nat.sub 10485761 (Nat.add (Nat.mul 3 A) (Nat.mul 3 B))) 4) fun B' => k A' B' 0 m)
    (k A B 1 m)
noncomputable def pas2 {α : Type} (A B r m : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  cr r
    (frN (Nat.add A (Nat.pow 3 m)) fun A' => pas1 A' B 0 m k)
    (frN (Nat.add B (Nat.mul 2 (Nat.pow 3 (Nat.sub m 1)))) fun B' => pas1 A B' 1 m k)
    (frN (Nat.add A (Nat.pow 3 (Nat.sub m 1))) fun A' => frN (Nat.add B (Nat.pow 3 (Nat.sub m 1))) fun B' => pas1 A' B' 2 m k)
def ds (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)
def okk (A : Nat) : Nat := Nat.add (Nat.sub 524288 A) (Nat.sub A 1572864)
noncomputable def czS (n : Nat) (ih : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (A B r m A' B' r' m' : Nat) : Nat :=
  bb (Nat.beq (Nat.add (Nat.add (Nat.add (okk A) (okk B)) (Nat.add (okk A') (okk B'))) (Nat.add (Nat.sub m 9) (Nat.sub m' 9))) 0)
   (frN (ds m m') fun dm => bb (Nat.ble dm 1)
     (frN (Nat.add (ds A A') (ds B B')) fun dd =>
      bb (Nat.beq (Nat.add (Nat.add dm (Nat.add r r')) (ds dd 1)) 0) (Nat.pow 2 (Nat.succ n))
       (bb (Nat.beq (Nat.add (Nat.add dm (ds r r')) dd) 0) 0
        (Nat.add
        (pas1 A B r m fun a b s l => pas1 A' B' r' m' fun a' b' s' l' => ih a b s l a' b' s' l')
        (pas2 A B r m fun a b s l => pas2 A' B' r' m' fun a' b' s' l' => ih a b s l a' b' s' l'))))
     0) 0
noncomputable def cz (n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ _ _ _ _ _ _ => 0) (fun n ih => czS n ih) n
noncomputable def czR (n : Nat) : Nat := Nat.add
  (pas1 1048576 1048576 0 0 fun a b s l => pas1 1048577 1048576 0 0 fun a' b' s' l' => cz n a b s l a' b' s' l')
  (pas2 1048576 1048576 0 0 fun a b s l => pas2 1048577 1048576 0 0 fun a' b' s' l' => cz n a b s l a' b' s' l')

theorem nd_eq (a b : Nat) : Nat.div a b = a/b := rfl
theorem nmo_eq (a b : Nat) : Nat.mod a b = a%b := rfl
theorem nmu_eq (a b : Nat) : Nat.mul a b = a*b := rfl
theorem npo_eq (a b : Nat) : Nat.pow a b = a^b := rfl
theorem frN_eq {α : Type} (x : Nat) (f : Nat → α) : frN x f = f x := by cases x <;> rfl
theorem cr_0 {α : Type} (x y z : α) : cr 0 x y z = x := rfl
theorem cr_1 {α : Type} (x y z : α) : cr 1 x y z = y := rfl
theorem cr_2 {α : Type} (x y z : α) : cr 2 x y z = z := rfl
theorem bb_t {α : Type} (x y : α) : bb true x y = x := rfl
theorem bb_f {α : Type} (x y : α) : bb false x y = y := rfl
/-- (A,B,r,m) encodes the state o, with the coordinates shifted by 2^20 -/
def Enc (A B r m : Nat) (o : Orb) : Prop := (A:Int) = o.v.re + 1048576 ∧ (B:Int) = o.v.im + 1048576 ∧ r = o.r ∧ m = o.m
theorem okk_0 {A : Nat} (h : okk A = 0) : 524288 ≤ A ∧ A ≤ 1572864 := by
  unfold okk at h; simp only [Nat.add_eq, Nat.sub_eq] at h; omega
theorem pas1_ok {α : Type} {A B r m : Nat} {o : Orb} (h : Enc A B r m o) (b : Ben o) (hA : A ≤ 1650000) (hB : B ≤ 1650000) (hA' : 500000 ≤ A) (hB' : 500000 ≤ B)
    (k : Nat → Nat → Nat → Nat → α) : ∃ a' b' r' m', pas1 A B r m k = k a' b' r' m' ∧ Enc a' b' r' m' (stp o) := by
  obtain ⟨v, r0, m0, P⟩ := o; obtain ⟨x, y⟩ := v
  obtain ⟨h1, h2, h3, h4⟩ := h; unfold Ben at b; simp only at *; subst h3 h4
  rcases b with rfl | ⟨rfl, b⟩ | ⟨rfl, b⟩
  · unfold pas1; simp only [cr_0, frN_eq, Nat.add_eq, Nat.sub_eq, nd_eq, nmo_eq]
    by_cases hv : (A+B)%2 = 0
    · rw [show Nat.beq ((A+B)%2) 0 = true by rw [hv]; rfl, bb_t]
      refine ⟨_, _, _, _, rfl, ?_⟩
      have p : Even ⟨x,y⟩ := by unfold Even; simp only; omega
      simp only [Enc, stp, p, if_true, halve]; refine ⟨?_, ?_, trivial, trivial⟩ <;> omega
    · rw [show Nat.beq ((A+B)%2) 0 = false by rw [show (A+B)%2 = 1 by omega]; rfl, bb_f]
      refine ⟨_, _, _, _, rfl, ?_⟩
      have p : ¬ Even ⟨x,y⟩ := by unfold Even; simp only; omega
      simp only [Enc, stp, p, if_true, if_false]; exact ⟨h1, h2, trivial, trivial⟩
  · unfold pas1; simp only [cr_1, frN_eq, Nat.add_eq, Nat.sub_eq, nd_eq, nmu_eq]
    refine ⟨_, _, _, _, rfl, ?_⟩
    have q := half3_spec b
    have h3 : p^3 = ⟨-2,2⟩ := by decide
    have hu := u_isU ⟨x,y⟩
    rw [h3] at q
    show Enc _ _ _ _ ⟨half3 ⟨x,y⟩, 0, m, _⟩
    generalize half3 ⟨x,y⟩ = w at *; generalize u ⟨x,y⟩ = e at *
    have q1 := congrArg G.re q; have q2 := congrArg G.im q; simp at q1 q2
    unfold Enc; simp only
    rcases hu with hu|hu|hu|hu <;> subst hu <;> simp at q1 q2 <;> refine ⟨?_, ?_, trivial, trivial⟩ <;> omega
  · unfold pas1; simp only [cr_2]
    exact ⟨_, _, _, _, rfl, h1, h2, rfl, rfl⟩
theorem pow3_le {m : Nat} (h : m ≤ 9) : 3^m ≤ 19683 := by
  have := Nat.pow_le_pow_right (show 3 > 0 by omega) h; omega
theorem re_pow (m : Nat) : ((3:G)^m).re = ((3^m:Nat):Int) ∧ ((3:G)^m).im = 0 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [show (3:G)^(m+1) = 3^m*3 by grind]; simp only [mul_re, mul_im, ih.1, ih.2]
    rw [Nat.pow_succ]; simp
theorem pas2_0 {α : Type} (A B m : Nat) (k : Nat → Nat → Nat → Nat → α) : pas2 A B 0 m k = pas1 (A+3^m) B 0 m k := by
  unfold pas2; rw [cr_0, frN_eq, Nat.add_eq, npo_eq]
theorem pas2_1 {α : Type} (A B m : Nat) (k : Nat → Nat → Nat → Nat → α) : pas2 A B 1 m k = pas1 A (B+2*3^(m-1)) 1 m k := by
  unfold pas2; rw [cr_1, frN_eq, Nat.add_eq, npo_eq, nmu_eq, Nat.sub_eq]
theorem pas2_2 {α : Type} (A B m : Nat) (k : Nat → Nat → Nat → Nat → α) : pas2 A B 2 m k = pas1 (A+3^(m-1)) (B+3^(m-1)) 2 m k := by
  unfold pas2; rw [cr_2, frN_eq, frN_eq, Nat.add_eq, Nat.add_eq, npo_eq, Nat.sub_eq]
theorem pas2_ok {α : Type} {A B r m : Nat} {o o' : Orb} (h : Enc A B r m o) (b : Ben o') (sh : Shift o o' 1) (hA : A ≤ 1572864) (hB : B ≤ 1572864) (hA' : 524288 ≤ A) (hB' : 524288 ≤ B) (hm : m ≤ 9)
    (k : Nat → Nat → Nat → Nat → α) : ∃ a' b' r' m', pas2 A B r m k = k a' b' r' m' ∧ Enc a' b' r' m' (stp o') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨s1, s2, _, s4⟩ := sh
  rcases s4 with ⟨c, e⟩ | ⟨c, _, n, hn, e⟩ | ⟨c, _, n, hn, e⟩
  · have e1 := congrArg G.re e; have e2 := congrArg G.im e
    have q := re_pow o.m; have := pow3_le hm
    simp [q.1, q.2, -Int.natCast_pow] at e1 e2
    rw [c] at h3; subst h3
    rw [pas2_0]
    rw [← h4] at e1; generalize 3^m = W at *
    have E : Enc (A+W) B 0 m o' := by unfold Enc; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    exact pas1_ok E b (by omega) (by omega) (by omega) (by omega) k
  · have e1 := congrArg G.re e; have e2 := congrArg G.im e
    have q := re_pow n; have := pow3_le (show n ≤ 9 by omega)
    have p2 : p^2 = ⟨0,2⟩ := by decide
    rw [p2] at e1 e2
    simp [q.1, q.2, -Int.natCast_pow] at e1 e2
    rw [c] at h3; subst h3
    rw [pas2_1, show m - 1 = n by omega]
    generalize 3^n = W at *
    have E : Enc A (B+2*W) 1 m o' := by unfold Enc; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    exact pas1_ok E b (by omega) (by omega) (by omega) (by omega) k
  · have e1 := congrArg G.re e; have e2 := congrArg G.im e
    have q := re_pow n; have := pow3_le (show n ≤ 9 by omega)
    have p2 : p = ⟨1,1⟩ := rfl
    rw [p2] at e1 e2
    simp [q.1, q.2, -Int.natCast_pow] at e1 e2
    rw [c] at h3; subst h3
    rw [pas2_2, show m - 1 = n by omega]
    generalize 3^n = W at *
    have E : Enc (A+W) (B+W) 2 m o' := by unfold Enc; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    exact pas1_ok E b (by omega) (by omega) (by omega) (by omega) k
theorem unit_ds {a b a' b' : Int} (h : (a = a' ∧ (b' = b+1 ∨ b = b'+1)) ∨ (b = b' ∧ (a' = a+1 ∨ a = a'+1))) : IsU (⟨a',b'⟩ - ⟨a,b⟩ : G) := by
  have : ∀ x y : Int, (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)) → IsU ⟨x,y⟩ := by
    rintro x y (⟨rfl, rfl|rfl⟩ | ⟨rfl, rfl|rfl⟩) <;> decide
  exact this (a'-a) (b'-b) (by omega)
/-- the count with natural numbers never exceeds the true proportion -/
theorem cz_ok (n : Nat) : ∀ (t : Nat) (z : G) (A B r m A' B' r' m' : Nat), Enc A B r m (orb 0 0 z t) → Enc A' B' r' m' (orb 1 0 z t) →
    ((cz n A B r m A' B' r' m':Nat):Rat) ≤ ((2^n:Nat):Rat)*Ri 1 n (t,z) := by
  induction n with
  | zero => intro t z A B r m A' B' r' m' _ _; simp only [Ri]; exact rle (by simp; rfl)
  | succ n ih =>
    intro t z A B r m A' B' r' m' h h'
    have R0 := Rat.mul_nonneg (nc0 (2^(n+1))) (Ri_nn 1 (n+1) (t,z))
    show ((czS n (cz n) A B r m A' B' r' m':Nat):Rat) ≤ _
    unfold czS; simp only [frN_eq, Nat.add_eq, Nat.sub_eq, npo_eq]
    cases c0 : Nat.beq (okk A + okk B + (okk A' + okk B') + (m - 9 + (m' - 9))) 0 with
    | false => exact R0
    | true =>
    have c0 := Nat.eq_of_beq_eq_true c0
    rw [bb_t]
    cases c1 : Nat.ble (ds m m') 1 with
    | false => exact R0
    | true =>
    rw [bb_t]
    have k1 := okk_0 (show okk A = 0 by omega); have k2 := okk_0 (show okk B = 0 by omega)
    have k3 := okk_0 (show okk A' = 0 by omega); have k4 := okk_0 (show okk B' = 0 by omega)
    cases c2 : Nat.beq (ds m m' + (r + r') + ds (ds A A' + ds B B') 1) 0 with
    | true =>
      have c2 := Nat.eq_of_beq_eq_true c2
      rw [bb_t]
      unfold ds at c2; simp only [Nat.add_eq, Nat.sub_eq] at c2
      have : Ri 1 (n+1) (t,z) = 1 := by
        obtain ⟨a1, a2, a3, a4⟩ := h; obtain ⟨b1, b2, b3, b4⟩ := h'
        simp only [Ri]; refine if_pos ⟨by omega, by omega, by omega, ?_⟩
        exact @unit_ds (orb 0 0 z t).v.re (orb 0 0 z t).v.im (orb 1 0 z t).v.re (orb 1 0 z t).v.im (by omega)
      rw [this]; exact rle (by simp)
    | false =>
    rw [bb_f]
    cases c3 : Nat.beq (ds m m' + ds r r' + (ds A A' + ds B B')) 0 with
    | true => exact R0
    | false =>
    rw [bb_f]
    have e : z + p^t = z + p^t*1 := by grind
    have s := orb_shift 0 0 z t 1; have s' := orb_shift 1 0 z t 1
    rw [← e] at s s'
    obtain ⟨a, b, x, y, q1, e1⟩ := pas1_ok h (orb_r ..) (by omega) (by omega) (by omega) (by omega) (fun a b s l => pas1 A' B' r' m' fun a' b' s' l' => cz n a b s l a' b' s' l')
    obtain ⟨a', b', x', y', q2, e2⟩ := pas1_ok h' (orb_r ..) (by omega) (by omega) (by omega) (by omega) (fun a' b' s' l' => cz n a b x y a' b' s' l')
    obtain ⟨a1, b1, x1, y1, q3, e3⟩ := pas2_ok h (orb_r ..) s (by omega) (by omega) (by omega) (by omega) (by omega) (fun a b s l => pas2 A' B' r' m' fun a' b' s' l' => cz n a b s l a' b' s' l')
    obtain ⟨a1', b1', x1', y1', q4, e4⟩ := pas2_ok h' (orb_r ..) s' (by omega) (by omega) (by omega) (by omega) (by omega) (fun a' b' s' l' => cz n a1 b1 x1 y1 a' b' s' l')
    rw [q1, q2, q3, q4]
    have i0 := ih (t+1) z _ _ _ _ _ _ _ _ e1 e2
    have i1 := ih (t+1) (z+p^t) _ _ _ _ _ _ _ _ e3 e4
    rw [Rat.natCast_add, Nat.pow_succ, Rat.natCast_mul]
    have rr : (Ri 1 n (t+1,z) + Ri 1 n (t+1,z+p^t))/2 ≤ Ri 1 (n+1) (t,z) := by
      have le1 : ∀ n s, Ri 1 n s ≤ 1 := by
        intro n; induction n with
        | zero => intro s; simp only [Ri]; grind
        | succ n ih => intro s; simp only [Ri]; have := ih (f0 s); have := ih (f1 s); split <;> grind
      simp only [Ri, f0, f1]; have := le1 n (t+1,z); have := le1 n (t+1,z+p^t); split <;> grind
    have := mll rr (nc0 (2^n))
    simp; grind
theorem czR_ok (n : Nat) : ((czR n:Nat):Rat) ≤ ((2^(n+1):Nat):Rat)*Pr n := by
  have h : Enc 1048576 1048576 0 0 (orb 0 0 0 0) := ⟨rfl, rfl, rfl, rfl⟩
  have h' : Enc 1048577 1048576 0 0 (orb 1 0 0 0) := ⟨rfl, rfl, rfl, rfl⟩
  have e : (0:G) + p^0 = 0 + p^0*1 := by grind
  have s := orb_shift 0 0 0 0 1; have s' := orb_shift 1 0 0 0 1
  rw [← e] at s s'
  obtain ⟨a, b, x, y, q1, e1⟩ := pas1_ok h (orb_r ..) (by omega) (by omega) (by omega) (by omega) (fun a b s l => pas1 1048577 1048576 0 0 fun a' b' s' l' => cz n a b s l a' b' s' l')
  obtain ⟨a', b', x', y', q2, e2⟩ := pas1_ok h' (orb_r ..) (by omega) (by omega) (by omega) (by omega) (fun a' b' s' l' => cz n a b x y a' b' s' l')
  obtain ⟨a1, b1, x1, y1, q3, e3⟩ := pas2_ok h (orb_r ..) s (by omega) (by omega) (by omega) (by omega) (by omega) (fun a b s l => pas2 1048577 1048576 0 0 fun a' b' s' l' => cz n a b s l a' b' s' l')
  obtain ⟨a1', b1', x1', y1', q4, e4⟩ := pas2_ok h' (orb_r ..) s' (by omega) (by omega) (by omega) (by omega) (by omega) (fun a' b' s' l' => cz n a1 b1 x1 y1 a' b' s' l')
  have i0 := cz_ok n 1 0 _ _ _ _ _ _ _ _ e1 e2
  have i1 := cz_ok n 1 (0+p^0) _ _ _ _ _ _ _ _ e3 e4
  unfold czR; rw [q1, q2, q3, q4, Nat.add_eq, Rat.natCast_add, Nat.pow_succ, Rat.natCast_mul]
  unfold Pr; simp only [f0, f1]
  rw [show ((2:Nat):Rat) = 2 from rfl]; grind
theorem czR_use (n v : Nat) (h : Nat.ble v (czR n) = true) : (v:Rat) ≤ ((2^(n+1):Nat):Rat)*Pr n := by
  have a := czR_ok n
  have b : (v:Rat) ≤ ((czR n:Nat):Rat) := Rat.natCast_le_natCast.2 (Nat.le_of_ble_eq_true h)
  exact Rat.le_trans b a
theorem Ri_le1 (n : Nat) (s : Nat × G) : Ri 1 n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [Ri]; grind
  | succ n ih => simp only [Ri]; have := ih (f0 s); have := ih (f1 s); split <;> grind
theorem Pr_le1 (n : Nat) : Pr n ≤ 1 := by
  unfold Pr; have := Ri_le1 n (f0 (0,0)); have := Ri_le1 n (f1 (0,0)); grind
theorem czR_15 : Nat.ble 26288 (czR 15) = true := by decide +kernel
theorem nz1 (x : Rat) (h : ((26288:Nat):Rat) ≤ ((65536:Nat):Rat)*x) : 26288/65536 ≤ x := by
  simp only [Rat.natCast_ofNat] at h; grind
theorem nz2 (x : Rat) (h : 26288/65536 ≤ x) : 1669/1000*(1 - x) < 1 := by grind
theorem Pr_15 : 26288/65536 ≤ Pr 15 := nz1 _ (czR_use 15 26288 czR_15)
/-- E_1[Z] ≥ 1.669: more than the direct count over 2^24 classes gave (1.657) -/
theorem Z_1669 : ∃ m, 1669/1000 ≤ Z 1 m := by
  have a := Pr_15; have h := Pr_le1 15
  exact Z_renewal 15 _ (by decide +kernel) (nz2 _ a) h
end G

namespace G
open Classical
/-! ### Direct reading of the quantities: means over 2^n choices of digits -/
/-- active time: both points free, different parities -/
def Atv (o o' : Orb) : Prop := o.r = 0 ∧ o'.r = 0 ∧ ¬ (Even o.v ↔ Even o'.v)
/-- number N of active times in the first n steps -/
noncomputable def Na : Nat → Orb → Orb → Nat
  | 0, _, _ => 0
  | n+1, o, o' => (if Atv o o' then 1 else 0) + Na n (stp o) (stp o')
theorem Atv_sh (d : G) (t : Nat) (z x : G) : Atv (orb 0 0 (z+p^t*x) t) (orb d 0 (z+p^t*x) t) ↔ Atv (orb 0 0 z t) (orb d 0 z t) := by
  have s := orb_rmP 0 0 z t x; have s' := orb_rmP d 0 z t x
  unfold Atv; rw [s.1, s'.1]
  by_cases h : (orb 0 0 z t).r = 0
  · by_cases h' : (orb d 0 z t).r = 0
    · rw [orb_free h, orb_free h']; simp only [flips]; grind
    · simp [h']
  · simp [h]
theorem Av_one (n : Nat) : Av n (fun _ => (1:Rat)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Av, ih]; grind
theorem ite_pq {P Q : Prop} [i : Decidable P] [i' : Decidable Q] (h : P ↔ Q) : (if P then (1:Rat) else 0) = if Q then 1 else 0 := by
  by_cases p : P
  · rw [if_pos p, if_pos (h.1 p)]
  · rw [if_neg p, if_neg (fun q => p (h.2 q))]
/-- act = proportion of the choices of digits with at least j active times -/
theorem act_Av (d : G) (n j t : Nat) (z : G) : act d j n (t, z) =
    Av n (fun x => if j ≤ Na n (orb 0 0 (z+p^t*x) t) (orb d 0 (z+p^t*x) t) then 1 else 0) := by
  induction n generalizing j t z with
  | zero => cases j <;> simp [act, Av, Na]
  | succ n ih =>
    cases j with
    | zero => simp only [act, Nat.zero_le, if_true]; exact (Av_one _).symm
    | succ j =>
      have e0 : ∀ i, act d i n (t+1, z) = Av n (fun x => if i ≤ Na n (orb 0 0 (z+p^t*(p*x)) (t+1)) (orb d 0 (z+p^t*(p*x)) (t+1)) then 1 else 0) := fun i => by
        rw [ih]; exact Av_ext n fun x => by rw [show z + p^(t+1)*x = z + p^t*(p*x) by grind]
      have e1 : ∀ i, act d i n (t+1, z+p^t) = Av n (fun x => if i ≤ Na n (orb 0 0 (z+p^t*(1+p*x)) (t+1)) (orb d 0 (z+p^t*(1+p*x)) (t+1)) then 1 else 0) := fun i => by
        rw [ih]; exact Av_ext n fun x => by rw [show z + p^t + p^(t+1)*x = z + p^t*(1+p*x) by grind]
      have hh : Att d (t,z) ↔ Atv (orb 0 0 z t) (orb d 0 z t) := Iff.rfl
      simp only [act, f0, f1, e0, e1, Av, Na, Atv_sh, orb, hh]
      by_cases h : Atv (orb 0 0 z t) (orb d 0 z t)
      · simp only [if_pos h]
        congr 2 <;> exact Av_ext n fun x => by
          exact ite_pq (by omega)
      · simp only [if_neg h]
        congr 2 <;> exact Av_ext n fun x => by
          exact ite_pq (by omega)
/-- P(N ≥ j within n steps), with z running over the 2^n choices of the first n digits -/
theorem A_mean (d : G) (j n : Nat) : A d j n = Av n (fun z => if j ≤ Na n ⟨z, 0, 0, 0⟩ ⟨z+d, 0, 0, 0⟩ then 1 else 0) := by
  unfold A; rw [act_Av]; exact Av_ext n fun x => ite_pq (by
    simp only [orb]; rw [show 0 + p^0*x + 0 = x by grind, show 0 + p^0*x + d = x+d by grind])
/-- mean of the number of active times at level 0 in the first n steps -/
theorem Z_mean (d : G) (n : Nat) : Z d n = Av n (fun z => Kc n ⟨z, 0, 0, 0⟩ ⟨z+d, 0, 0, 0⟩) := by
  unfold Z; rw [zz_Av]; exact Av_ext n fun x => by
    simp only [orb]; rw [show 0 + p^0*x + 0 = x by grind, show 0 + p^0*x + d = x+d by grind]
/-! ### Numerical values -/
noncomputable def hn (n : Nat) : Nat := Nat.rec 1 (fun n x => (2*n+1)*x) n
noncomputable def hd (n : Nat) : Nat := Nat.rec 1 (fun n x => (2*n+2)*x) n
theorem h0_nd (n : Nat) : h0 n*((hd n:Nat):Rat) = ((hn n:Nat):Rat) := by
  induction n with
  | zero => rw [h0_0, show hd 0 = 1 from rfl, show hn 0 = 1 from rfl]; grind
  | succ n ih =>
    have r := h0_rec n
    rw [show hd (n+1) = (2*n+2)*hd n from rfl, show hn (n+1) = (2*n+1)*hn n from rfl, Rat.natCast_mul, Rat.natCast_mul, ← ih,
      Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul]
    simp only [Rat.natCast_ofNat]; grind
theorem hd_pos (n : Nat) : 0 < hd n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (by omega) ih
theorem hnd_100 : Nat.ble (3175*(hd 100*hd 100)) (10000*(100*(hn 100*hn 100))) = true := by decide +kernel
theorem cq_num (n : Nat) (h : Nat.ble (3175*(hd n*hd n)) (10000*(n*(hn n*hn n))) = true) : 3175/10000 ≤ cq n := by
  have a := Nat.le_of_ble_eq_true h
  have b := Rat.natCast_le_natCast.2 a
  have e := h0_nd n
  have p : (0:Rat) < ((hd n:Nat):Rat) := by exact_mod_cast hd_pos n
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at b
  rw [← e] at b; unfold cq
  generalize ((hd n:Nat):Rat) = D at *; generalize h0 n = H at *; generalize (n:Rat) = m at *
  have pp := Rat.mul_pos p p
  false_or_by_contra; rename_i g
  have := Rat.mul_lt_mul_of_pos_right (show m*(H*H) < 3175/10000 by grind) pp; grind
theorem cq_100 : 3175/10000 ≤ cq 100 := cq_num 100 hnd_100
/-! ## Proposition 14 -/
/-- **(a)** for d ≠ 0 the mean number of active times at level 0 is finite, and at least 1 -/
theorem prop14_a (d : G) (hd : d ≠ 0) : (∃ B : Nat, ∀ n, Z d n ≤ (B:Rat)) ∧ ∀ e : Rat, 0 < e → ∃ n, 1 - e ≤ Z d n :=
  ⟨(Z_lim d).imp fun _ h => h.2, Z_one d hd⟩
/-- **(b)** P(N > j) / h(j) → E[Z], with h(j) = C(2j,j)/4^j, that is about 1/√(πj) -/
theorem prop14_b (d : G) (e : Rat) (he : 0 < e) : ∃ j0, ∀ j, j0 ≤ j → ∃ n0, ∀ n, n0 ≤ n →
    h0 j*(Z d n - e) ≤ A d (j+1) n ∧ A d (j+1) n ≤ h0 j*(Z d n + e) := tail_bound d e he
/-- **(c)** if ρ < 6 · (n h(n)²) · E[Z within m]², then k(1-f_k)² ≥ ρ for every large k.
As n grows n h(n)² increases to 1/π (Wallis), so the bound is √(6/π) E[Z]. -/
theorem prop14_c (d : G) (m n : Nat) (hn : 1 ≤ n) (ρ : Rat) (hρ : ρ < 6*(n*(h0 n*h0 n))*(Z d m*Z d m)) :
    ∃ k0, ∀ k : Nat, k0 ≤ k → ρ*(((2^k:Nat):Rat)*((2^k:Nat):Rat)) ≤ (k:Rat)*(((2^k - decided d k:Nat):Rat)*((2^k - decided d k:Nat):Rat)) := by
  obtain ⟨k0, h⟩ := constant_bound d m n hn ρ hρ
  refine ⟨k0, fun k hk => ?_⟩
  rw [← qr_count]
  have := mle (h k hk) (Rat.mul_nonneg (nc0 (2^k)) (nc0 (2^k))); grind
theorem al_nat (d : G) (R : Nat) (h : ∃ k0, ∀ k : Nat, k0 ≤ k → ((R:Rat)/10000)*(((2^k:Nat):Rat)*((2^k:Nat):Rat)) ≤ (k:Rat)*(((2^k - decided d k:Nat):Rat)*((2^k - decided d k:Nat):Rat))) :
    ∃ k0, ∀ k, k0 ≤ k → R*(2^k*2^k) ≤ 10000*(k*((2^k - decided d k)*(2^k - decided d k))) := by
  obtain ⟨k0, h⟩ := h
  refine ⟨k0, fun k hk => Rat.natCast_le_natCast.1 ?_⟩
  have := h k hk
  simp only [Rat.natCast_mul] at *
  simp only [Rat.natCast_ofNat]; grind
/-- **for every d ≠ 0**: (1-f_k(d)) √k ≥ 1.38 for every large k (1.38² = 1.9044) -/
theorem prop14_138 (d : G) (hd : d ≠ 0) : ∃ k0, ∀ k, k0 ≤ k → 19044*(2^k*2^k) ≤ 10000*(k*((2^k - decided d k)*(2^k - decided d k))) := by
  apply al_nat
  obtain ⟨m, hm⟩ := Z_one d hd (1/100000) (by decide +kernel)
  refine prop14_c d m 100 (by omega) _ ?_
  have c := cq_100; unfold cq at c
  have a := sqle (show (0:Rat) ≤ 1 - 1/100000 by decide +kernel) hm
  generalize Z d m*Z d m = w at *; generalize ((100:Nat):Rat)*(h0 100*h0 100) = x at *
  have := mle c (show 0 ≤ w by grind)
  simp only [Rat.natCast_ofNat]; grind
/-- **for d = 1**: (1-f_k(1)) √k ≥ 2.30 for every large k (2.30² = 5.29) -/
theorem prop14_230 : ∃ k0, ∀ k, k0 ≤ k → 52900*(2^k*2^k) ≤ 10000*(k*((2^k - decided 1 k)*(2^k - decided 1 k))) := by
  apply al_nat
  obtain ⟨m, hm⟩ := Z_1669
  refine prop14_c 1 m 100 (by omega) _ ?_
  have c := cq_100; unfold cq at c
  have a := sqle (show (0:Rat) ≤ 1669/1000 by decide +kernel) hm
  generalize Z 1 m*Z 1 m = w at *; generalize ((100:Nat):Rat)*(h0 100*h0 100) = x at *
  have := mle c (show 0 ≤ w by grind)
  simp only [Rat.natCast_ofNat]; grind
end G
#print axioms G.prop14_a
#print axioms G.prop14_b
#print axioms G.prop14_c
#print axioms G.prop14_138
#print axioms G.prop14_230
#print axioms G.A_mean
#print axioms G.Z_mean

/-! Final statements written out in full, as a check -/
example : ∀ d : G, d ≠ 0 → ∃ k0, ∀ k, k0 ≤ k → 19044*(2^k*2^k) ≤ 10000*(k*((2^k - G.decided d k)*(2^k - G.decided d k))) := G.prop14_138
example : ∃ k0, ∀ k, k0 ≤ k → 52900*(2^k*2^k) ≤ 10000*(k*((2^k - G.decided 1 k)*(2^k - G.decided 1 k))) := G.prop14_230
