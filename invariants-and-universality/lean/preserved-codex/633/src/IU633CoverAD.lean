import IU633TailGame
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {K Q R : M.obj}
set_option maxHeartbeats 2200000
set_option maxRecDepth 3500

def touches (M : Model.{u}) (R q a : M.obj) :=
  ∃ x : Real M, q = cls x ∧ M.mem (M.ordered a x.v) R
def color (M : Model.{u}) (K R q : M.obj) := pick M.empty fun a =>
  M.mem a K ∧ touches M R q a ∧ ∀ b, M.mem b K → touches M R q b → a = b ∨ M.mem a b

theorem touchDef {q a : Γ → M.obj} (R : M.obj) (v : V C q) (d : V C a) :
    D C (fun z => touches M R (q z) (a z)) := by
  unfold touches; apply D.exR
  have r := RV.view (V.last C)
  exact (v.up.eq (clsDef r)).and ((d.up.ord r.v).mem (V.const _))
theorem colorDef {q : Γ → M.obj} (K R : M.obj) (v : V C q) :
    V C (fun z => color M K R (q z)) := by
  unfold color; apply V.pick (V.const _)
  repeat' first | with_reducible apply touchDef | fo1

theorem colorSpec (k : (model M).ordinal K)
    (cover : ∀ x, M.mem x (reals M) → ∃ a, M.mem a K ∧ M.mem (M.ordered a x) R)
    (x : Real M) :
    M.mem (color M K R (cls x)) K ∧ touches M R (cls x) (color M K R (cls x)) := by
  obtain ⟨i,hi,h⟩ := cover x.v ((M.power_spec _ _).mpr x.sub)
  obtain ⟨Z,hz⟩ := sep K (touchDef R (V.const (cls x)) (V.root M))
  obtain ⟨a,ha,la⟩ := k.2 Z (fun _ t => ((hz _).mp t).1)
    ⟨i,(hz _).mpr ⟨hi,x,rfl,h⟩⟩
  let P a := M.mem a K ∧ touches M R (cls x) a ∧
    ∀ b, M.mem b K → touches M R (cls x) b → a = b ∨ M.mem a b
  have l := (hz _).mp ha
  have u : P a := ⟨l.1,l.2,fun b g t => la _ ((hz _).mpr ⟨g,t⟩)⟩
  have uniq (b) (hb : P b) : b = a := by
    rcases hb.2.2 a l.1 l.2 with e|v
    · exact e
    rcases u.2.2 b hb.1 hb.2.1 with e|w
    · exact e.symm
    · exact ((model M).asym _ _ v w).elim
  unfold color; rw [pick_spec u uniq]; exact l

/-- The countable-section instance, proved only for the obstruction needed by Chan. -/
theorem noCoverAD (ad : AD M) : NoCover M := by
  intro K k R _ count cover
  obtain ⟨Q,hq⟩ := quotient_exists M
  have q := (quotient_iff (M:=M) _).mp hq
  let f := color M K R
  let P z := ∃ x y, z = M.ordered x y ∧ M.mem (f x) (f y)
  have pd : D (base M) P := by
    unfold P f; repeat' first | with_reducible apply colorDef | fo1
  obtain ⟨B,hb⟩ := sep (cart M Q Q) pd
  have test (x y : Real M) :
      M.mem (M.ordered (cls x) (cls y)) B ↔ M.mem (f (cls x)) (f (cls y)) := by
    rw [hb]; constructor
    · rintro ⟨_,a,b,e,h⟩
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
      exact h
    · exact fun h => ⟨(cart_spec (M:=M) _ _ _).mpr
        ⟨_,_,rfl,(q _).mpr ⟨_,rfl⟩,(q _).mpr ⟨_,rfl⟩⟩,_,_,rfl,h⟩
  obtain ⟨b,u,v⟩ := TailGame.squareAD ad Q B (fun _ h => ((hb _).mp h).1)
  obtain ⟨G,d,h⟩ := common u v
  let x := send G (zero M)
  have hx := h _ (pass d (zero M))
  obtain ⟨H,c,w⟩ := common hx.1 hx.2
  have l := colorSpec k cover x
  obtain ⟨J,a,t⟩ := avoidCount (count _ l.1)
  obtain ⟨F,e,s⟩ := saturated a
  obtain ⟨D,i,j⟩ := both c e
  let y := send D (zero M)
  have hy := j _ (pass i (zero M))
  have r := w y hy.1
  have m := (test x y).symm.trans r.1
  have n := (test y x).symm.trans r.2
  have nb : ¬ b := fun v' => (model M).asym _ _ (m.mpr v') (n.mpr v')
  have z := colorSpec k cover y
  have eq : f (cls y) = f (cls x) :=
    (ordChain k z.1 l.1).resolve_right (fun p => nb (p.elim n.mp m.mp))
  obtain ⟨p,hp,rp⟩ := z.2
  apply t _ (s y hy.2 p ((cls_eq _ _).mp hp))
  apply (cut_mem (M:=M) (reals M) (p:=fun v' => M.mem (M.ordered (f (cls x)) v') R)
    (by fo) _).mpr
  rw [← eq]; exact ⟨(M.power_spec _ _).mpr p.sub,rp⟩

theorem chanAD (ad : AD M) (hk : (model M).ordinal K)
    (hq : QuotSet M Q) {f : M.obj → M.obj} (v : V (base M) f)
    (maps : ∀ a, M.mem a K → M.mem (f a) Q) :
    (model M).count M.omega (img M K f) :=
  chan (perfect (PerfectGame.perfectSet ad)) (noCoverAD ad) hk hq v maps
end IU633FO
