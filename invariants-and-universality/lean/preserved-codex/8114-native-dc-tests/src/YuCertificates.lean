import YuVerify

/-! Finite proof tables admit union and one more justified configuration.
The quantifiers in the evaluator and in its correctness predicate are
definable using the pure membership syntax of the imported model. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
namespace Finite
variable {X : Real M} {r s t e i₀ y₀ : N M}

theorem mask_of_pred {P : N M → Prop} (d : LocalPred M P) (b : Bounded P) :
    ∃ s, ∀ w, Mask s w ↔ P w := by
  obtain ⟨m,l⟩ := b
  let f := fun i => if P i then (1 : N M) else 0
  have h : Inside f :=
    graph_exists (Num.cond (d (Num.norm (V.root M))) (Num.const _) (Num.const _))
  refine ⟨tab m f,fun w => ?_⟩
  rw [Mask,lo_tab]
  by_cases e : w < m
  · rw [look_tab h e]
    by_cases z : P w <;> simp [e,f,z,nz]
  exact iff_of_false (fun a => e a.1) (fun a => e (l w a))

theorem merge (h : Verified X s) (g : Verified X t) :
    ∃ r, Verified X r ∧ Contains s r ∧ Contains t r := by
  obtain ⟨r,v⟩ := mask_of_pred (P:=fun i => Mask s i ∨ Mask t i)
    (fun i => (maskD (Num.const s) i).or (maskD (Num.const t) i))
    ⟨plus (lo s) (lo t),fun _ e =>
      e.elim (fun p => tll p.1 (leP _ _)) (fun p => tll p.1 (leQ _ _))⟩
  have u : Contains s r := fun _ _ _ p => (v _).mpr (.inl p)
  have w : Contains t r := fun _ _ _ p => (v _).mpr (.inr p)
  refine ⟨r,fun e i y p => ?_,u,w⟩
  exact ((v _).mp p).elim (fun q => rule_mono u (h e i y q)) (fun q => rule_mono w (g e i y q))

theorem insert (h : Verified X t) (d : Rule X t e i₀ y₀) : Out X e i₀ y₀ := by
  let k := cp e (cp i₀ y₀)
  obtain ⟨r,v⟩ := mask_of_pred (P:=fun i => Mask t i ∨ i = k)
    (fun i => (maskD (Num.const t) i).or (i.eq (Num.const k)))
    ⟨plus (lo t) (S k),fun _ p =>
      p.elim (fun l => tll l.1 (leP _ _)) (by rintro rfl; exact tll (next _) (leQ _ _))⟩
  have u : Contains t r := fun _ _ _ p => (v _).mpr (.inl p)
  refine ⟨r,fun f j z p => ?_,(v _).mpr (.inr rfl)⟩
  apply rule_mono u
  rcases (v _).mp p with q|q
  · exact h f j z q
  obtain ⟨rfl,w⟩ := cp_inj q
  obtain ⟨rfl,rfl⟩ := cp_inj w
  exact d

theorem empty (x : Real M) : Verified x 0 :=
  fun _ _ _ h => (empty_mask _ h).elim

def Implements (x : Real M) (e : N M) (f : Fn M) :=
  ∀ i y, Out x e i y ↔ f i = y

def Coded (x : Real M) (f : Fn M) := ∃ e, Implements x e f

theorem codedD {v : Γ → Fn M} (x : Real M) (u : FnV A v) :
    D A (fun z => Coded x (v z)) := by
  apply D.exN; apply D.allN; apply D.allN
  let i := (Num.norm (V.last A.up)).up
  let y := Num.norm (V.last A.up.up)
  exact (outD x (Num.norm (V.last A)).up.up i y).iff ((u.up.up.up.call i).eq y)

theorem codedSet (x : Real M) :
    ∃ W, ∀ f, Table W f ↔ Inside f ∧ Coded x f := by
  obtain ⟨W,u⟩ := sep (M.power (M.power (M.power M.omega)))
    (p:=fun z => Coded x (val M z)) (codedD x (FnV.rd (V.root _)))
  refine ⟨W,fun f => ⟨?_,?_⟩⟩
  · rintro ⟨z,m,g⟩
    exact ⟨⟨z,g⟩,g.fun_eq ▸ ((u z).mp m).2⟩
  rintro ⟨⟨z,g⟩,p⟩
  exact ⟨z,(u z).mpr ⟨graph_bound g,by rwa [g.fun_eq]⟩,g⟩

variable {p q l : Fn M} {a b c : N M}

theorem Implements.gives (h : Implements X e p) (i : N M) : Out X e i (p i) :=
  (h i _).mpr rfl
theorem Implements.read (h : Implements X e p) (v : Verified X s) (r : Row s e i₀ y₀) :
    p i₀ = y₀ := (h _ _).mp ⟨s,v,r⟩

theorem baseCode {x : Real M} {e : N M} {p : Fn M}
    (z : ∀ t i y, Rule x t e i y ↔ y = p i) : Coded x p := by
  refine ⟨e,fun i y => ⟨?_,fun g => insert (empty _) ((z _ _ _).mpr g.symm)⟩⟩
  rintro ⟨t,v,u⟩
  exact ((z _ _ _).mp (v _ _ _ u)).symm

theorem unary (h : Implements X a p) (g : Fn M) {c : N M}
    (z : ∀ t i y, Rule X t c i y ↔ ∃ v, Row t a i v ∧ y = g v) :
    Coded X (fun i => g (p i)) := by
  refine ⟨c,fun i y => ⟨?_,?_⟩⟩
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,d⟩ := (z _ _ _).mp (v _ _ _ u)
    exact (congrArg g (h.read v r)).trans d.symm
  rintro rfl
  obtain ⟨t,v,r⟩ := h.gives i
  exact insert v ((z _ _ _).mpr ⟨_,r,rfl⟩)

theorem compose_code (h : Implements X a p) (g : Implements X b q) :
    Coded X (fun i => p (q i)) := by
  refine ⟨comp a b,fun i y => ⟨?_,?_⟩⟩
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,d⟩ := (rule_comp _ _ _ _ _ _).mp (v _ _ _ u)
    exact (congrArg p (g.read v r)).trans (h.read v d)
  rintro rfl
  obtain ⟨t,v,r⟩ := g.gives i
  obtain ⟨s,u,d⟩ := h.gives (q i)
  obtain ⟨_,w,j,k⟩ := merge v u
  exact insert w ((rule_comp _ _ _ _ _ _).mpr ⟨_,j _ _ _ r,k _ _ _ d⟩)

theorem pair_code (h : Implements X a p) (g : Implements X b q) :
    Coded X (fun i => cp (p i) (q i)) := by
  refine ⟨pair a b,fun i y => ⟨?_,?_⟩⟩
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,n,d,s⟩ := (rule_pair _ _ _ _ _ _).mp (v _ _ _ u)
    dsimp only
    rw [h.read v r,g.read v d,s]
  rintro rfl
  obtain ⟨t,v,r⟩ := g.gives i
  obtain ⟨s,u,d⟩ := h.gives i
  obtain ⟨_,w,j,k⟩ := merge v u
  exact insert w ((rule_pair _ _ _ _ _ _).mpr ⟨_,k _ _ _ d,_,j _ _ _ r,rfl⟩)

theorem branch_code (h : Implements X a p) (g : Implements X b q) (l₀ : Implements X c l) :
    Coded X (fun i => if p i = 0 then q i else l i) := by
  refine ⟨branch a b c,fun i y => ⟨?_,?_⟩⟩
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,d⟩ := (rule_branch _ _ _ _ _ _ _).mp (v _ _ _ u)
    dsimp only
    rw [h.read v r]
    by_cases z : m = 0
    · rw [ite_eq_left z] at d ⊢
      exact g.read v d
    rw [ite_eq_right z] at d ⊢
    exact l₀.read v d
  rintro rfl
  dsimp only
  obtain ⟨t,v,r⟩ := h.gives i
  by_cases z : p i = 0
  · obtain ⟨s,u,d⟩ := g.gives i
    obtain ⟨_,w,j,k⟩ := merge v u
    exact insert w ((rule_branch _ _ _ _ _ _ _).mpr ⟨_,j _ _ _ r,by
      rw [ite_eq_left z,ite_eq_left z]; exact k _ _ _ d⟩)
  obtain ⟨s,u,d⟩ := l₀.gives i
  obtain ⟨_,w,j,k⟩ := merge v u
  exact insert w ((rule_branch _ _ _ _ _ _ _).mpr ⟨_,j _ _ _ r,by
    rw [ite_eq_right z,ite_eq_right z]; exact k _ _ _ d⟩)

end Finite
end IU8114
