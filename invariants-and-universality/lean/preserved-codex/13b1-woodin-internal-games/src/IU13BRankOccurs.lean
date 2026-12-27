import IU13B1Reflection
import IU13BGmSepGames

/-! Freeze an early witness from an actual internal event relation,
then find a common stage for the parameter and two input reals. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection
variable {M : ZFCModel.{0}} {B S V X a b r x y : M.obj}

def Occurs (M : ZFCModel.{0}) (B a r : M.obj) :=
  ∃ b i, M.mem b a ∧ IU16410.ZFCModel.Columns13B1.entry M B b i r

theorem dOccurs (M : ZFCModel.{0}) (B a r : Nat) :
    M.D (fun s => Occurs M (s B) (s a) (s r)) := by
  unfold Occurs entry
  int16410

theorem Occurs.real (h : Occurs M B a r) (z : Bank13B2.output M M.omegaTwo M.omegaOne M.omega B) :
    real M r := by
  obtain ⟨_,_,_,p⟩ := h
  obtain ⟨hb,hi,rfl⟩ := (entry_iff z).mp p
  exact row_real z hb hi

theorem freeze_event {J : M.obj → M.obj → Prop}
    (z : Bank13B2.output M M.omegaTwo M.omegaOne M.omega B) (s : Stationary M S)
    (v : M.Rel S (M.power M.omega) V J)
    (early : ∀ a, M.mem a S → ∃ r, Occurs M B a r ∧ J a r) :
    ∃ r X, real M r ∧ M.sub X S ∧ unbounded M X ∧ ∀ a, M.mem a X → J a r := by
  obtain ⟨R,q⟩ := M.relate S (M.power M.omega) (push B (M.env V))
    (fun u => Occurs M (u 2) (u 0) (u 1) ∧ M.atPair (u 3) (u 0) (u 1))
    (by apply ZFCModel.D.both; · apply dOccurs
        apply ZFCModel.D.atPair)
  change M.Rel S (M.power M.omega) R (fun a r => Occurs M B a r ∧ M.atPair V a r) at q
  obtain ⟨f,m,k⟩ := select q (fun a ha => by
    obtain ⟨r,h,p⟩ := early _ ha
    exact ⟨r,h.real z,h,(v.2 _ _ ha (h.real z)).mpr p⟩)
  obtain ⟨_,_,r,X,_,_,t,_,hr,u,far,eq⟩ := fixed_real s z m (fun a ha => by
    obtain ⟨b,i,l,p⟩ := (k _ ha).1
    exact ⟨b,i,l,((entry_iff z).mp p).2⟩)
  have sub : M.sub X S := fun _ h => t _ (u _ h)
  refine ⟨r,X,hr,sub,far,?_⟩
  intro a ha
  apply (v.2 _ _ (sub _ ha) hr).mp
  rw [← eq a ha]
  exact (k _ (sub _ ha)).2

theorem Occurs.later (h : Occurs M B a r) (hb : M.mem b M.omegaTwo) (ab : M.mem a b) :
    Occurs M B b r := by
  obtain ⟨j,i,p,g⟩ := h
  exact ⟨j,i,M.laws.omegaTwo_spec.1.1.2.1 _ hb _ ab _ p,g⟩

theorem three_early (cover : ∀ u, real M u → ∃ a, M.mem a M.omegaTwo ∧ Occurs M B a u)
    (sub : M.sub X M.omegaTwo) (far : unbounded M X)
    (hx : real M x) (hy : real M y) (hr : real M r) :
    ∃ a, M.mem a X ∧ Occurs M B a x ∧ Occurs M B a y ∧ Occurs M B a r := by
  obtain ⟨_,i,p⟩ := cover _ hx
  obtain ⟨_,j,q⟩ := cover _ hy
  obtain ⟨_,k,w⟩ := cover _ hr
  obtain ⟨_,u,l,h⟩ := reach i j
  obtain ⟨_,v,g,e⟩ := reach u k
  obtain ⟨a,ha,d⟩ := far _ v
  have o := sub _ ha
  exact ⟨a,ha,((p.later u l).later v g).later o d,((q.later u h).later v g).later o d,
    (w.later v e).later o d⟩

end IU13B.ModelBT.Wadge.Projective
