import K852Events
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
open IU851 (times UnitValue Adds)
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {P Q T : Real M → Prop} {n m w : N M} {μ : M.obj}

theorem event_add (law : IU851.BorelProb M μ) (p : Region M P) (q : Region M Q)
    (t : Region M T) (a : IU851.Borel M (event P)) (b : IU851.Borel M (event Q))
    (dis : ∀ x, P x → Q x → False) (e : ∀ x, T x ↔ P x ∨ Q x) :
    Adds M (read M μ (event P)) (read M μ (event Q)) (read M μ (event T)) := by
  have r : event T = IU851.cup M (event P) (event Q) := by
    apply M.ext; intro z
    rw [IU851.mem_cup,mem_event p,mem_event q,mem_event t,e,and_or_left]
  rw [r]
  exact law.add _ _ a b (fun z h k => dis _ ((mem_event p _).mp h).2 ((mem_event q _).mp k).2)

theorem same_atom (law : IU851.Fair M μ) {w v : N M} (u : Level n w) (t : Level n v) :
    read M μ (event (atom n w)) = read M μ (event (atom n v)) := by
  obtain ⟨a,rfl⟩ := u
  obtain ⟨b,rfl⟩ := t
  obtain ⟨_,s,p⟩ := cylinder a n
  obtain ⟨_,r,q⟩ := cylinder b n
  exact law.2 n _ _ _ _ s r p q

theorem split_atom (law : IU851.Fair M μ) (u : Level n w) :
    let X := read M μ (event (atom (S n) (extend w 0)))
    Adds M X X (read M μ (event (atom n w))) := by
  have a := child u (b:=0) (.inl rfl)
  have b := child u (b:=1) (.inr rfl)
  have r := event_add law.1 (atomR _ _) (atomR _ _) (atomR n w)
    (atom_measurable a) (atom_measurable b)
    (fun _ l k => nz (extend_inj u u (Eq.trans (Eq.symm k) l)).2) (by
      intro x
      unfold atom
      rw [cyl_extend]
      constructor
      · intro e; rw [e,bit]; split <;> simp
      exact fun p => p.elim (fun t => (extend_inj (n:=n) ⟨x,rfl⟩ u t).1)
        (fun t => (extend_inj (n:=n) ⟨x,rfl⟩ u t).1))
  rw [←same_atom law a b] at r
  exact r

theorem atom_upper (law : IU851.Fair M μ) (v : Level n w) :
    Upper M (read M μ (event (atom n w))) 1 (pow n) := by
  obtain ⟨a,rfl⟩ := v
  let F := fun i => atom i (Cyl a i)
  have d : ChoiceDef M F := fun t x => atomD t (cylD (RV.const _) t) x
  apply D.ind (r:=fun i => Upper M (read M μ (event (F i))) 1 (pow i)) _ _ _ n
  · let j := Num.norm (V.root M)
    exact upperD ((V.const _).rd (eventD d j)) (Num.const _) (stretchD (Num.const _) j)
  · intro k b _ q
    rw [pow,stretch_zero,mul1,oneMul]
    exact below_lt (law.1.values _ (atom_measurable ⟨a,rfl⟩)) q
  · intro i p
    have l : Level i (Cyl a i) := ⟨a,rfl⟩
    have c := child l (b:=0) (.inl rfl)
    have u := upper_half p (law.1.values _ (atom_measurable c)) (split_atom law l)
    rw [same_atom law c (w:=extend (Cyl a i) 0) (v:=Cyl a (S i)) ⟨a,rfl⟩] at u
    rw [pow,stretch_s]
    exact u

def initial (n : N M) (f : Fn M) (i : N M) (x : Real M) :=
  ∃ j, j < i ∧ f j = Cyl x n

theorem initialD (n : N M) {f : Fn M} (r : Inside f) : ChoiceDef M (initial n f) := by
  intro Γ A i x u v
  apply D.exN
  let j := Num.norm (V.last A)
  exact (j.lt u.up).and (((FnV.fixed r).call j).eq (cylD v.up (Num.const _)))
theorem initialL (n : N M) (f : Fn M) (i : N M) : Local n (initial n f i) :=
  fun _ _ e ⟨j,l,t⟩ => ⟨j,l,t.trans (cyl_eq e)⟩

theorem local_upper (law : IU851.Fair M μ) (p : Region M P) (l : Local n P) :
    Upper M (read M μ (event P)) (size P n) (pow n) := by
  obtain ⟨g,h⟩ := size_card p n
  let f := val M g
  have d : ChoiceDef M (initial n f) := initialD _ (fnVal _ _)
  have r (i) : Region M (initial n f i) := fun t => d (Num.const _) t
  have e : P = initial n f (size P n) := by
    funext x; apply propext
    exact ⟨fun a => (h.2 _).mp ⟨x,rfl,a⟩,fun t => from_slice l ((h.2 _).mpr t)⟩
  have aux (i : N M) : i ≤ size P n →
      Upper M (read M μ (event (initial n f i))) i (pow n) := by
    apply D.ind (r:=fun j => j ≤ size P n →
      Upper M (read M μ (event (initial n f j))) j (pow n)) _ _ _ i
    · let j := Num.norm (V.root M)
      exact (j.le (Num.const _)).imp (upperD ((V.const _).rd (eventD d j)) j (Num.const _))
    · have z : event (initial n f 0) = M.empty := by
        apply M.ext; intro z
        rw [mem_event (r 0)]
        exact iff_of_false (fun ⟨_,j,b,_⟩ => lt0 j b) (M.empty_spec _)
      rw [z,law.1.zero]
      exact fun _ _ _ _ t => (IU851.lower_zero _ _ t).elim
    · intro j ih t
      have a := Sle.mp t
      have u : Level n (f j) := by obtain ⟨x,v,_⟩ := h.has a; exact ⟨x,v⟩
      have s := event_add law.1 (r j) (atomR n (f j)) (r (S j))
        (local_measurable (r j) (initialL _ _ _)) (atom_measurable u)
        (by
          rintro x ⟨i,b,z⟩ y
          exact ne_of_lt b (h.1 i j (trans b a) a (z.trans y)))
        (by
          intro x
          constructor
          · rintro ⟨i,b,z⟩
            rcases ltS.mp b with rfl|w
            · exact .inr z.symm
            exact .inl ⟨_,w,z⟩
          · rintro (⟨i,b,z⟩|z)
            · exact ⟨i,trans b (next _),z⟩
            exact ⟨j,next _,Eq.symm z⟩)
      have v := upper_add s (pow_pos _) (ih (le_of_lt a)) (atom_upper law u)
      rwa [show j ⊞ 1 = S j by rw [show (1:N M) = S 0 from rfl,ps,p0]] at v
  exact (congrArg (fun Q => Upper M (read M μ (event Q)) (size P n) (pow n)) e).mpr
    (aux _ (refl _))
end IU852FO
