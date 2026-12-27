import J821Readout
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

def PayDef (M : Model.{u}) (P : Fn M → Fn M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {f g : Γ → M.obj},
    V A f → V A g → D A (fun a => P (val M (f a)) (val M (g a)))

def PlaysI (s p q : Fn M) := ∀ n, p n = s (cp n (history p q n))
def PlaysII (s p q : Fn M) := ∀ n, q n = s (cp (cp n (history p q n)) (p n))

theorem payoff {P : Fn M → Fn M → Prop} (d : PayDef M P) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
    ∀ p q : Fn M, Inside p → Inside q →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ P p q) := by
  let B := M.power (M.power (M.power M.omega))
  let Q := fun z => ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧
    Graph (val M g) g ∧ P (val M f) (val M g)
  have e : D (base M) Q := by
    unfold Q
    apply D.ex; apply D.ex
    refine D.and (by fg) (D.and (by fg) (D.and (by fg) ?_))
    exact d (V.last _).up (V.last _)
  obtain ⟨W,w⟩ := sep (M.power (M.power B)) e
  refine ⟨W,fun z h => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,r,b,c,_⟩ := ((w _).mp h).2
    exact ⟨_,_,f,g,b,c,r⟩
  · rintro ⟨z,⟨f,g,h,k,rfl⟩,m⟩
    obtain ⟨a,b,l,_,_,r⟩ := ((w _).mp m).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) l
    rwa [h.fun_eq,k.fun_eq] at r
  · intro r
    obtain ⟨f,h⟩ := hp
    obtain ⟨g,k⟩ := hq
    exact ⟨_,⟨f,g,h,k,rfl⟩,(w _).mpr ⟨pair_bound (graph_bound h) (graph_bound k),
      f,g,rfl,by rwa [h.fun_eq],by rwa [k.fun_eq],by rwa [h.fun_eq,k.fun_eq]⟩⟩

theorem determine (ad : AD M) {P : Fn M → Fn M → Prop} (d : PayDef M P) :
    (∃ s, Inside s ∧ ∀ p q, Inside p → Inside q → PlaysI s p q → P p q) ∨
    (∃ s, Inside s ∧ ∀ p q, Inside p → Inside q → PlaysII s p q → ¬P p q) := by
  obtain ⟨W,h,e⟩ := payoff d
  rcases ad W h with ⟨s,hs,w⟩ | ⟨s,hs,w⟩
  · exact .inl ⟨s,hs,fun p q a b u => (e p q a b).mp
      ((w _ _ a b (by simpa only [ite_true,PlaysI] using u)).mpr trivial)⟩
  · exact .inr ⟨s,hs,fun p q a b u v =>
      (w _ _ a b (by simpa only [ite_false,PlaysII] using u)).mp ((e _ _ a b).mpr v)⟩

def CatPay (M : Model.{u}) (R : M.obj) (p q : Fn M) :=
  ¬ Rel R (input p q) (witness q)

theorem cat_def (R : M.obj) : PayDef M (CatPay M R) := by
  intro Γ A f g u v
  exact (relD (V.const R) ((FnV.rd u).stream (FnV.rd v)).tape (FnV.rd v).response.tape).neg

theorem cat_strategy (ad : AD M) {R : M.obj} (h : Total M R) :
    ∃ s, Inside s ∧ ∀ p q : Fn M, Inside p → Inside q → PlaysII s p q →
      Rel R (input p q) (witness q) := by
  rcases determine ad (cat_def R) with ⟨s,hs,w⟩ | ⟨s,hs,w⟩
  · obtain ⟨b,r⟩ := h (Fusion.common s)
    have hv := bitIn b
    have k := w _ _ (Fusion.first_in hs hv) (Fusion.second_in hs hv) (Fusion.follows hs hv)
    rw [CatPay,Fusion.fused hs hv,Fusion.given hs] at k
    exact (k r).elim
  · exact ⟨s,hs,fun p q a b u => not_not.mp (w p q a b u)⟩

end IU821FO

