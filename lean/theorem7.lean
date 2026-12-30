/-
  Collatz on the Gaussian integers, map T: Theorem 7 (Theorem 4.8 of the paper; merging is reachable from every distance and
  every state). Lean 4.33, without Mathlib. To check it: lean theorem7.lean
  The final statements are at the end: theorem7a, theorem7b, theorem7b_dense.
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
#print axioms G.theorem7a
#print axioms G.theorem7b
#print axioms G.theorem7b_dense
