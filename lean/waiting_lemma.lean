/-
  WAITING LEMMA (for the factor 8 of Conjecture B; Lemma 7.7 of the paper). Collatz on the Gaussian integers, map T.
  The first lines, up to the lemma, are clock.lean with its code unchanged (definitions and lemmas already checked).
  New statements at the end: waiting0, waiting_bridge, waiting1, waiting2, waiting3_unit, waiting3_count.
  The factor 8 is not proved here (nor anywhere else).
  Lean 4.33, without Mathlib. To check it: lean waiting_lemma.lean
-/
/-
  Collatz on the Gaussian integers, map T: the "clock" step of Theorem 10 (Theorem 5.1 of the paper), points (1)-(4).
  Lean 4.33, without Mathlib. To check it: lean clock.lean
  The definitions and the first lemmas are the same as in theorem7.lean. The final statements are at the end.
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

/-! ## Waiting lemma (for the factor 8 of Conjecture B)

  Pair (x, y = 3^k x + c) with x odd and c even: the two points have the same parity, they are odd,
  and both make 3z+u and then three divisions. The new gap c'' is defined by
      π³·c'' = 3c + u(3^k x + c) − 3^k·u(x)            (`NewGap`)
  Final statements: waiting0 (c'' exists), waiting_bridge (it is indeed the new gap), waiting1, waiting2,
  waiting3_unit, waiting3_count.
-/
@[simp] theorem re_4 : (4 : G).re = 4 := rfl
@[simp] theorem im_4 : (4 : G).im = 0 := rfl

/-- the gap after an odd step of both points and three divisions -/
def NewGap (k : Nat) (x c c'' : G) : Prop := p^3*c'' = 3*c + u ((3:G)^k*x + c) - (3:G)^k * u x

theorem p3_cancel {a b : G} (h : p^3*a = p^3*b) : a = b := by
  have h' : p*(p*(p*a)) = p*(p*(p*b)) := by grind
  exact p_cancel (p_cancel (p_cancel h'))

/-- u does not change when a multiple of π³ is added to an odd number -/
theorem u_p3 (z w : G) (hz : ¬ Even z) : u (z + p^3*w) = u z := by
  obtain ⟨s, hs⟩ := odd_form z hz
  have e1 : ∀ Z U : G, Z = U + p^3*s → Z + p^3*w = U + p^3*(s+w) := by
    intro Z U h; subst h; grind
  rw [e1 z (u z) hs, u_spec _ (u_isU z)]

theorem waiting_y {k : Nat} {ε q x c : G} (hε : ε = 1 ∨ ε = -1) (hq : (3:G)^k = ε - p^4*q)
    (hx : ¬ Even x) (hc : Even c) : u ((3:G)^k*x + c) = u (ε * u x + c) := by
  obtain ⟨s, hs⟩ := odd_form x hx
  obtain ⟨t, ht⟩ := (even_iff c).1 hc
  have hU : IsU (ε * u x) := isU_mul hε (u_isU x)
  have hodd : ¬ Even (ε * u x + c) := by rw [ht]; exact isU_odd hU
  have e1 : ∀ X U : G, X = U + p^3*s →
      (ε - p^4*q)*X + c = (ε * U + c) + p^3*(ε*s - p*q*X) := by
    intro X U h; subst h; grind
  rw [hq, e1 x (u x) hs, u_p3 _ _ hodd]

/-- the numerator of c'' is (u(e+c) − e − c) plus a multiple of π⁴, with e = ±u(x) -/
theorem waiting_N {k : Nat} {ε q x c : G} (hε : ε = 1 ∨ ε = -1) (hq : (3:G)^k = ε - p^4*q)
    (hx : ¬ Even x) (hc : Even c) :
    3*c + u ((3:G)^k*x + c) - (3:G)^k * u x
      = (u (ε * u x + c) - ε * u x - c) + p^4*(q * u x - c) := by
  rw [waiting_y hε hq hx hc, hq, p4]
  generalize u (ε * u x + c) = V
  generalize u x = U
  grind

/-- core of the lemma: c'' is even exactly when π⁴ divides u(e+c) − e − c -/
theorem waiting_A {k : Nat} {ε q x c c'' : G} (hε : ε = 1 ∨ ε = -1) (hq : (3:G)^k = ε - p^4*q)
    (hx : ¬ Even x) (hc : Even c) (h : NewGap k x c c'') :
    Even c'' ↔ ValGe 4 (u (ε * u x + c) - ε * u x - c) := by
  unfold NewGap at h
  rw [waiting_N hε hq hx hc] at h
  generalize u (ε * u x + c) - ε * u x - c = D at *
  generalize q * u x - c = E at *
  constructor
  · intro hp
    obtain ⟨m, hm⟩ := (even_iff c'').1 hp
    refine ⟨m - E, ?_⟩
    rw [hm] at h
    grind
  · rintro ⟨m, hm⟩
    rw [hm] at h
    apply (even_iff c'').2
    refine ⟨m + E, ?_⟩
    apply p3_cancel
    rw [h]; grind

/-- **(0)** the gap c'' exists: π³ divides 3c + u(3^k x + c) − 3^k u(x) -/
theorem waiting0 (k : Nat) (x c : G) (hx : ¬ Even x) (hc : Even c) : ∃ c'', NewGap k x c c'' := by
  obtain ⟨ε, q, hε, hq⟩ := pow3 k
  obtain ⟨t, ht⟩ := (even_iff c).1 hc
  have hU : IsU (ε * u x) := isU_mul hε (u_isU x)
  have hodd : ¬ Even (ε * u x + c) := by rw [ht]; exact isU_odd hU
  obtain ⟨s, hs⟩ := odd_form _ hodd
  refine ⟨-s + p*(q * u x - c), ?_⟩
  unfold NewGap
  rw [waiting_N hε hq hx hc]
  generalize u (ε * u x + c) = V at *
  generalize q * u x - c = E
  generalize ε * u x = e at *
  grind

/-- c'' is indeed the new gap: if x' = (3x + u(x))/π³, then 3^k x' + c'' = (3y + u(y))/π³ with y = 3^k x + c -/
theorem waiting_bridge (k : Nat) (x c c'' x' : G) (h : NewGap k x c c'') (hx' : p^3*x' = 3*x + u x) :
    p^3*((3:G)^k*x' + c'') = 3*((3:G)^k*x + c) + u ((3:G)^k*x + c) := by
  unfold NewGap at h
  generalize (3:G)^k = t at *
  generalize u (t*x + c) = V at *
  generalize u x = U at *
  grind

/-- **(1)** if π⁴ divides c (that is w ≥ 4, or c = 0), c'' is even -/
theorem waiting1 (k : Nat) (x c c'' : G) (hx : ¬ Even x) (hc : ValGe 4 c) (h : NewGap k x c c'') :
    Even c'' := by
  obtain ⟨ε, q, hε, hq⟩ := pow3 k
  obtain ⟨s, hs⟩ := hc
  have hpc : Even c := (even_iff c).2 ⟨p^3*s, by rw [hs]; grind⟩
  have hU : IsU (ε * u x) := isU_mul hε (u_isU x)
  have hu : u (ε * u x + c) = ε * u x := by
    have e : ε * u x + c = ε * u x + p^3*(p*s) := by rw [hs]; grind
    rw [e, u_spec _ hU]
  rw [waiting_A hε hq hx hpc h, hu]
  exact ⟨-s, by rw [hs]; grind⟩

/-- **(2)** if w = 3, c'' is odd -/
theorem waiting2 (k : Nat) (x c c'' : G) (hx : ¬ Even x) (hc : Val 3 c) (h : NewGap k x c c'') :
    ¬ Even c'' := by
  obtain ⟨ε, q, hε, hq⟩ := pow3 k
  obtain ⟨s, hs, hodd⟩ := hc
  have hpc : Even c := (even_iff c).2 ⟨p^2*s, by rw [hs]; grind⟩
  have hU : IsU (ε * u x) := isU_mul hε (u_isU x)
  have hu : u (ε * u x + c) = ε * u x := by rw [hs, u_spec _ hU]
  rw [waiting_A hε hq hx hpc h, hu]
  rintro ⟨m, hm⟩
  apply hodd
  apply (even_iff s).2
  refine ⟨-m, ?_⟩
  apply p3_cancel
  rw [hs] at hm
  generalize ε * u x = e at *
  grind

/-- **(3), first part** (true for every even c): the parity of c'' depends on x only through u(x) -/
theorem waiting3_unit (k : Nat) (c x1 x2 c1 c2 : G) (hc : Even c) (h1 : ¬ Even x1) (h2 : ¬ Even x2)
    (hu : u x1 = u x2) (s1 : NewGap k x1 c c1) (s2 : NewGap k x2 c c2) : Even c1 ↔ Even c2 := by
  obtain ⟨ε, q, hε, hq⟩ := pow3 k
  rw [waiting_A hε hq h1 hc s1, waiting_A hε hq h2 hc s2, hu]

/-- π⁴ divides z, in coordinates -/
theorem valGe4_iff (z : G) : ValGe 4 z ↔ z.re % 4 = 0 ∧ z.im % 4 = 0 := by
  constructor
  · rintro ⟨s, rfl⟩; rw [p4]; simp; omega
  · rintro ⟨h1, h2⟩; refine ⟨⟨-(z.re/4), -(z.im/4)⟩, ?_⟩; rw [p4]; ext <;> simp <;> omega

def Q4 (z : G) : Prop := z.re % 4 = 0 ∧ z.im % 4 = 0
instance (z : G) : Decidable (Q4 z) := inferInstanceAs (Decidable (_ ∧ _))
/-- 1 if the unit e gives an odd c'', 0 if it gives an even one -/
def nd (e c : G) : Nat := if Q4 (u (e + c) - e - c) then 0 else 1

theorem four_units_p : (4:G) = p^3*(-p) := by decide

theorem nd_per (e c0 s : G) (hodd : ¬ Even (e + c0)) : nd e (c0 + 4*s) = nd e c0 := by
  have e1 : e + (c0 + 4*s) = (e + c0) + p^3*(-p*s) := by rw [four_units_p]; grind
  have hq : ∀ A : G, Q4 (A - e - (c0 + 4*s)) ↔ Q4 (A - e - c0) := by
    intro A; unfold Q4; simp; omega
  unfold nd
  rw [e1, u_p3 _ _ hodd]
  simp only [hq]

def classes12 : List G := [⟨1,1⟩, ⟨1,3⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨0,2⟩, ⟨2,0⟩]

theorem count_units0 : ∀ c0 ∈ classes12, nd 1 c0 + nd (-1) c0 + nd ⟨0,1⟩ c0 + nd ⟨0,-1⟩ c0 = 2 := by decide
theorem odd_sums0 : ∀ c0 ∈ classes12, ¬ Even (1 + c0) ∧ ¬ Even (-1 + c0) ∧ ¬ Even (⟨0,1⟩ + c0) ∧ ¬ Even (⟨0,-1⟩ + c0) := by
  decide

theorem pw1 : p^1 = (⟨1,1⟩ : G) := by decide
theorem pw2 : p^2 = (⟨0,2⟩ : G) := by decide

/-- if w = 1 or w = 2, exactly two of the four units give an odd c'' -/
theorem count_units (c : G) (hc : Val 1 c ∨ Val 2 c) :
    nd 1 c + nd (-1) c + nd ⟨0,1⟩ c + nd ⟨0,-1⟩ c = 2 := by
  have hdec : c = (⟨c.re % 4, c.im % 4⟩ : G) + 4 * ⟨c.re / 4, c.im / 4⟩ := by ext <;> simp <;> omega
  have hmem : (⟨c.re % 4, c.im % 4⟩ : G) ∈ classes12 := by
    have h6 : (c.re % 4 = 1 ∧ c.im % 4 = 1) ∨ (c.re % 4 = 1 ∧ c.im % 4 = 3) ∨ (c.re % 4 = 3 ∧ c.im % 4 = 1)
        ∨ (c.re % 4 = 3 ∧ c.im % 4 = 3) ∨ (c.re % 4 = 0 ∧ c.im % 4 = 2) ∨ (c.re % 4 = 2 ∧ c.im % 4 = 0) := by
      rcases hc with ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
      · rw [pw1]; unfold Even at hs; simp; omega
      · rw [pw2]; unfold Even at hs; simp; omega
    rcases h6 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> decide
  have key : ∀ c0 s : G, c0 ∈ classes12 →
      nd 1 (c0 + 4*s) + nd (-1) (c0 + 4*s) + nd ⟨0,1⟩ (c0 + 4*s) + nd ⟨0,-1⟩ (c0 + 4*s) = 2 := by
    intro c0 s hm
    obtain ⟨d1, d2, d3, d4⟩ := odd_sums0 c0 hm
    rw [nd_per _ _ _ d1, nd_per _ _ _ d2, nd_per _ _ _ d3, nd_per _ _ _ d4]
    exact count_units0 c0 hm
  rw [hdec]; exact key _ _ hmem

theorem nd_of {e c cc : G} (h : Even cc ↔ ValGe 4 (u (e + c) - e - c)) :
    (if Even cc then 0 else 1 : Nat) = nd e c := by
  rw [valGe4_iff] at h
  have h' : Even cc ↔ Q4 (u (e + c) - e - c) := h
  unfold nd
  by_cases hp : Even cc
  · rw [if_pos hp, if_pos (h'.1 hp)]
  · rw [if_neg hp, if_neg (fun hh => hp (h'.2 hh))]

/-- **(3), second part**: if w = 1 or w = 2, among four odd points x₁..x₄ with the four different
    units (1, −1, i, −i), exactly two give an odd c'' -/
theorem waiting3_count (k : Nat) (c x1 x2 x3 x4 c1 c2 c3 c4 : G) (hc : Val 1 c ∨ Val 2 c)
    (o1 : ¬ Even x1) (o2 : ¬ Even x2) (o3 : ¬ Even x3) (o4 : ¬ Even x4)
    (u1 : u x1 = 1) (u2 : u x2 = -1) (u3 : u x3 = ⟨0,1⟩) (u4 : u x4 = ⟨0,-1⟩)
    (s1 : NewGap k x1 c c1) (s2 : NewGap k x2 c c2) (s3 : NewGap k x3 c c3) (s4 : NewGap k x4 c c4) :
    (if Even c1 then 0 else 1 : Nat) + (if Even c2 then 0 else 1) + (if Even c3 then 0 else 1)
      + (if Even c4 then 0 else 1) = 2 := by
  obtain ⟨ε, q, hε, hq⟩ := pow3 k
  have hpc : Even c := by
    rcases hc with ⟨s, rfl, _⟩ | ⟨s, rfl, _⟩
    · exact (even_iff _).2 ⟨s, by grind⟩
    · exact (even_iff _).2 ⟨p*s, by grind⟩
  have a1 := waiting_A hε hq o1 hpc s1
  have a2 := waiting_A hε hq o2 hpc s2
  have a3 := waiting_A hε hq o3 hpc s3
  have a4 := waiting_A hε hq o4 hpc s4
  rw [u1] at a1; rw [u2] at a2; rw [u3] at a3; rw [u4] at a4
  have hc2 := count_units c hc
  rcases hε with rfl | rfl
  · rw [show (1:G) * 1 = 1 by decide] at a1
    rw [show (1:G) * (-1) = -1 by decide] at a2
    rw [show (1:G) * ⟨0,1⟩ = ⟨0,1⟩ by decide] at a3
    rw [show (1:G) * ⟨0,-1⟩ = ⟨0,-1⟩ by decide] at a4
    rw [nd_of a1, nd_of a2, nd_of a3, nd_of a4]; exact hc2
  · rw [show (-1:G) * 1 = -1 by decide] at a1
    rw [show (-1:G) * (-1) = 1 by decide] at a2
    rw [show (-1:G) * ⟨0,1⟩ = ⟨0,-1⟩ by decide] at a3
    rw [show (-1:G) * ⟨0,-1⟩ = ⟨0,1⟩ by decide] at a4
    rw [nd_of a1, nd_of a2, nd_of a3, nd_of a4]; omega
/-- a case with numbers: k = 2, x = 1, c = 1+i (w = 1). The new gap is 2+i, odd -/
example : NewGap 2 1 ⟨1,1⟩ ⟨2,1⟩ ∧ ¬ Even (⟨2,1⟩ : G) ∧ Val 1 (⟨1,1⟩ : G) := by
  refine ⟨by unfold NewGap; decide, by decide, ⟨1, by decide, by decide⟩⟩
end G
#print axioms G.waiting0
#print axioms G.waiting_bridge
#print axioms G.waiting1
#print axioms G.waiting2
#print axioms G.waiting3_unit
#print axioms G.waiting3_count
