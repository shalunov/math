import IU892ConullOrder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d mu r a b e v k x y z s : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)

/-- Lexicographic initial segment of the actual closed carrier. -/
def Initial (a k w x : X) := ∀ y, y ∈ₘ a ↔ y ∈ₘ k ∧ Before w y x

theorem initialD {α : Type*} (a k w x : α) :
    D fun v : α → X => Initial (v a) (v k) (v w) (v x) := by
  unfold Initial
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply beforeD

theorem initial (Z : ZF X) (k w x : X) : ∃ a, Initial a k w x :=
  Z.cut k (fun v => Before (v (param w)) (v arg) (v (param x))) (by apply beforeD)

include Z hw hc in
theorem Initial.borel (ck : Closed k c w) (xc : x ∈ₘ c) (ha : Initial a k w x) :
    BorelSet a c w := by
  obtain ⟨u,h⟩ := initial Z c w x
  have op : OpenIn u c w := by
    refine ⟨fun y l => ((h y).mp l).1,fun y l => ?_⟩
    obtain ⟨yc,e⟩ := (h y).mp l
    obtain ⟨s,_,hs,_,sy,tx,t⟩ := e.neighborhoods Z hw hc yc xc
    exact ⟨s,hs,sy,fun z zc sz => (h z).mpr ⟨zc,t z x zc xc sz tx⟩⟩
  refine Cap.borel Z ?_ (closed_borel Z hw hc ck) (open_borel Z hw hc op)
  exact fun y => (ha y).trans (and_congr_right fun l =>
    ((h y).trans (and_iff_right (ck.1 _ l))).symm)

include Z hw hc in
theorem Initial.mono (sk : Sub k c) (xc : x ∈ₘ c) (yc : y ∈ₘ c)
    (ha : Initial a k w x) (hb : Initial b k w y) (xy : Before w x y) : Sub a b := by
  intro z h
  obtain ⟨zk,zx⟩ := (ha z).mp h
  exact (hb z).mpr ⟨zk,zx.trans Z hw hc (sk _ zk) xc yc xy⟩

include Z hw hc in
theorem common_at {t : X} (zc : z ∈ₘ c) (hs : Word s w) (ht : Word t w)
    (sz : Sub s z) (tz : Sub t z) :
    ∃ p, Word p w ∧ Sub p z ∧ Sub s p ∧ Sub t p := by
  rcases BM.word_compare Z hw hs ht with h|h|h
  · exact ⟨t,ht,tz,h,BM.sub_refl t⟩
  · exact ⟨s,hs,sz,BM.sub_refl s,h⟩
  · exact (h z (script Z hw hc zc).1.2.2 sz tz).elim

include Z hw hc hm in
theorem interval_nonnull (ck : Closed k c w) (sup : Supported r mu k c w)
    (dense : RightDense d r w) (xd : x ∈ₘ d) (yc : y ∈ₘ c)
    (ha : Initial a k w x) (hb : Initial b k w y) (xy : Before w x y)
    (de : DiffSet e b a) : ¬ NullBorel mu e c w := by
  have xc := ck.1 _ (sup.1 _ (dense.1 _ xd))
  obtain ⟨s,_,hs,_,sx,ty,g⟩ := xy.neighborhoods Z hw hc xc yc
  obtain ⟨z,zr,sz,xz⟩ := dense.2 x s xd hs sx
  have zc := ck.1 _ (sup.1 _ zr)
  obtain ⟨_,t,_,ht,px,tz,h⟩ := xz.neighborhoods Z hw hc xc zc
  obtain ⟨u,hu,uz,su,tu⟩ := common_at Z hw hc zc hs ht sz tz
  obtain ⟨m,cm⟩ := Z.cylinder k u
  intro ne
  refine sup.2 z u m zr hu uz cm
    (null_sub Z hw hm (cm.borel Z (closed_borel Z hw hc ck) hu) ne ?_)
  intro p hp
  obtain ⟨pk,up⟩ := (cm p).mp hp
  have pc := ck.1 _ pk
  have xp := h x p xc pc px (BM.sub_trans tu up)
  have py := g p y pc yc (BM.sub_trans su up) ty
  exact (de p).mpr ⟨(hb p).mpr ⟨pk,py⟩,fun pa => Before.irrefl Z hw hc xc
    (xp.trans Z hw hc xc pc xc ((ha p).mp pa).2)⟩

def Accum (mu k w x t : X) := ∃ a, Initial a k w x ∧ Get mu a t

theorem accumD {α : Type*} (mu k w x t : α) :
    D fun v : α → X => Accum (v mu) (v k) (v w) (v x) (v t) := by
  unfold Accum
  apply D.ex; apply D.conj; apply initialD; apply D.Get

include Z hw hc hm in
theorem accum_strict {u v : X} (ck : Closed k c w) (sup : Supported r mu k c w)
    (dense : RightDense d r w) (xd : x ∈ₘ d) (yc : y ∈ₘ c)
    (hu : Accum mu k w x u) (hv : Accum mu k w y v) (xy : Before w x y) :
    Sub u v ∧ ∃ i j, Get v i j ∧ ¬ Get u i j := by
  have xc := ck.1 _ (sup.1 _ (dense.1 _ xd))
  obtain ⟨a,ha,ga⟩ := hu
  obtain ⟨b,hb,gb⟩ := hv
  have ab := ha.mono Z hw hc ck.1 xc yc hb xy
  have ba := ha.borel Z hw hc ck xc
  have bb := hb.borel Z hw hc ck yc
  have hp := hm
  obtain ⟨_,_,F,cut,_⟩ := hp
  have sub : Sub u v := by
    intro p pu
    obtain ⟨i,j,_,_,h⟩ := (cut _ _ ga).1 p pu
    obtain ⟨v',g,t⟩ := hm.mono Z hw ba bb ab (i:=i) (j:=j) ⟨u,ga,p,h,pu⟩
    obtain rfl := F.2.2 _ _ _ g gb
    exact (h.read Z _).mp t
  refine ⟨sub,?_⟩
  by_contra bad
  have eq : u = v := by
    apply Z.ext
    intro p
    refine ⟨sub p,fun pv => ?_⟩
    obtain ⟨i,j,_,_,h⟩ := (cut _ _ gb).1 p pv
    exact Classical.byContradiction fun pu => bad ⟨i,j,⟨p,h,pv⟩,fun t => pu ((h.read Z u).mp t)⟩
  obtain ⟨e,de⟩ := Z.diff b a
  exact interval_nonnull Z hw hc hm ck sup dense xd yc ha hb xy de
    (null_gap_of_matching Z hw hm ba bb ab ga (eq.symm ▸ gb) de)

#print axioms accum_strict
end IU892Transfer
