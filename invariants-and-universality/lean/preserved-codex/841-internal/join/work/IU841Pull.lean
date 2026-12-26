import IU841FairBorel
import IURawComparisons842

/-! Inverse images, including the sequence of inverse images as one
internal graph. No quantification over external sequences of events. -/
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

variable {X Y b T S : M} {D : M → Prop}
def pulls (b : M) (D : M → Prop) (A : M) := ∃ U, IU842.inverseImage b A U ∧ D U

theorem invDef (b : M) : Binary (IU842.inverseImage b) := by
  intro α x y hx hy
  apply Form.all
  apply Form.equiv (Form.mem (Form.varAt _) (Form.liftV hy))
  apply Form.ex
  exact Form.both (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
    (Form.mem (Form.varAt _) (Form.liftV (Form.liftV hx)))

theorem invUnique (h : d.ZF) {U V : M} (hu : IU842.inverseImage b T U)
    (hv : IU842.inverseImage b T V) : U = V := h.unique hu hv

theorem invMem (hb : fn (el X) (el Y) b) {x y : M} (iv : IU842.inverseImage b T S)
    (xy : ap b x y) : E x S ↔ E y T :=
  (iv x).trans ⟨fun ⟨_,xp,hp⟩ => (apUnique hb xp xy) ▸ hp,fun hy => ⟨_,xy,hy⟩⟩

theorem invInside (hb : fn (el X) (el Y) b) (iv : IU842.inverseImage b T S) : sub S X := by
  intro x hx
  obtain ⟨_,xy,_⟩ := (iv x).mp hx
  exact (apTyped hb.1 xy).1

theorem pullSeq (h : d.ZF) {A : M → Prop} {f : M} (hf : fn d.N A f)
    (hp : ∀ a, A a → pulls b D a) :
    ∃ g, fn d.N D g ∧ ∀ i u, ap g i u ↔ ∃ a, ap f i a ∧ IU842.inverseImage b a u := by
  let R (i u : M) := ∃ a, ap f i a ∧ IU842.inverseImage b a u
  have hd : Binary R := by
    intro α x y hx hy
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _) (Form.liftV hx) (Form.varAt _))
      (invDef b (Form.varAt _) (Form.liftV hy))
  obtain ⟨g,hg,eg⟩ := collect h d.w D R hd (by
    intro i hi
    obtain ⟨a,⟨ha,ia⟩,_⟩ := hf.2 i hi
    obtain ⟨u,iu,_⟩ := hp a ha
    refine ⟨u,⟨a,ia,iu⟩,?_⟩
    rintro v ⟨t,it,iv⟩
    obtain rfl := apUnique hf ia it
    exact invUnique h iv iu) (by
    rintro i u _ ⟨a,ia,iu⟩
    obtain ⟨v,iv,hv⟩ := hp a (apTyped hf.1 ia).2
    exact invUnique h iv iu ▸ hv)
  exact ⟨g,hg,fun i u => (eg i u).trans ⟨And.right,fun t =>
    ⟨(apTyped hf.1 t.choose_spec.1).1,t⟩⟩⟩

theorem pullUnion {f g a u : M} {A : M → Prop} (hf : fn d.N A f)
    (hg : fn d.N D g) (e : ∀ i v, ap g i v ↔ ∃ t, ap f i t ∧ IU842.inverseImage b t v)
    (ua : IU842.unionSeq d.w f a) (uu : IU842.unionSeq d.w g u) :
    IU842.inverseImage b a u := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,v,hi,iv,xv⟩ := (uu x).mp hx
    obtain ⟨t,it,tv⟩ := (e _ _).mp iv
    obtain ⟨y,xy,yt⟩ := (tv x).mp xv
    exact ⟨y,xy,(ua y).mpr ⟨i,t,hi,it,yt⟩⟩
  · rintro ⟨y,xy,ya⟩
    obtain ⟨i,t,hi,it,yt⟩ := (ua y).mp ya
    obtain ⟨v,⟨_,iv⟩,_⟩ := hg.2 i hi
    obtain ⟨s,is',sv⟩ := (e _ _).mp iv
    obtain rfl := apUnique hf is' it
    exact (uu x).mpr ⟨i,v,hi,iv,(sv x).mpr ⟨y,xy,yt⟩⟩

def good (b Y : M) (D : M → Prop) (a : M) := sub a Y ∧ pulls b D a

theorem pullField (h : d.ZF) (hb : fn (el X) (el Y) b) (F : IU842.Field d.w X D) :
    IU842.Field d.w Y (good b Y D) := by
  have A := (zf842 h).fullField Y
  refine ⟨fun _ t => t.1,⟨subRefl _,X,?_,F.full⟩,?_,?_⟩
  · intro x
    exact ⟨fun hx => by
      obtain ⟨y,⟨hy,xy⟩,_⟩ := hb.2 x hx
      exact ⟨y,xy,hy⟩,fun ⟨_,xy,_⟩ => (apTyped hb.1 xy).1⟩
  · rintro a ⟨sa,u,iu,du⟩
    obtain ⟨c,sc,hc⟩ := A.compl a sa
    obtain ⟨v,dv,hv⟩ := F.compl u du
    refine ⟨c,⟨sc,v,?_,dv⟩,hc⟩
    intro x
    refine (hv x).trans ⟨?_,?_⟩
    · rintro ⟨hx,xu⟩
      obtain ⟨y,⟨hy,xy⟩,_⟩ := hb.2 x hx
      exact ⟨y,xy,(hc _).mpr ⟨hy,fun ya => xu ((iu _).mpr ⟨_,xy,ya⟩)⟩⟩
    · rintro ⟨y,xy,yc⟩
      exact ⟨(apTyped hb.1 xy).1,fun xu => ((hc _).mp yc).2 ((invMem hb iu xy).mp xu)⟩
  · intro f hf
    obtain ⟨g,hg,e⟩ := pullSeq h (fn842.mp hf) (fun _ t => t.2)
    obtain ⟨a,sa,ua⟩ := A.unions f (hf.toRange fun _ t => t.1)
    obtain ⟨u,du,uu⟩ := F.unions g (fn842.mpr hg)
    exact ⟨a,⟨sa,u,pullUnion (fn842.mp hf) hg e ua uu,du⟩,ua⟩

theorem pullNamed (h : d.ZF) (b Y : M) (n : IU842.named D) : IU842.named (good b Y D) := by
  obtain ⟨H,hh⟩ := n
  obtain ⟨P,hp⟩ := h.power Y
  have hd : (Set.univ : Set M).Definable₁ Language.graph
      {a | ∃ u, IU842.inverseImage b a u ∧ E u H} := by
    change Form.P (fun v : Fin 1 → M => ∃ u, IU842.inverseImage b (v 0) u ∧ E u H)
    apply Form.ex
    exact Form.both (invDef b (Form.varAt _) (Form.varAt _))
      (Form.mem (Form.varAt _) (Form.param _))
  obtain ⟨B,hB⟩ := h.separation _ hd P
  exact ⟨B,fun a => (hB a).trans (and_congr (hp _) (exists_congr fun u =>
    and_congr Iff.rfl (hh u)))⟩

theorem toUn {F : M → Prop} {f a : M} (hf : fn d.N F f) :
    IU842.unionSeq d.w f a ↔ un f a := by
  apply forall_congr'
  intro x
  exact iff_congr Iff.rfl (exists_congr fun i => exists_congr fun u =>
    ⟨And.right,fun t => ⟨(apTyped hf.1 t.1).1,t⟩⟩)

theorem nativeBor (h : d.Inputs K) : IU842.named d.bor ∧ IU842.Field d.w d.C d.bor := by
  obtain ⟨B,hB,_⟩ := IU822Internal.zf_borelFamily (zf822 h.zf)
  have eq : ∀ u, E u B ↔ d.bor u := fun u =>
    (memDef _ _).symm.trans ((hB.2 u).trans (bor822 h _))
  have sig := (sigma822 h _).mp hB.1
  refine ⟨⟨B,eq⟩,fun _ t => t.1,?_,?_,?_⟩
  · exact (bor822 h _).mp (IU822Internal.zf_borel_full (zf822 h.zf)
      (fun x => (memDef x _).trans (binary822 h x).symm))
  · intro a ba
    obtain ⟨u,hu,su⟩ := sig.2.2.1 a ((eq _).mpr ba)
    exact ⟨u,(eq _).mp hu,su⟩
  · intro f hf
    have ff : fn d.N (el B) f := widen (fn842.mp hf) fun a t => (eq a).mpr t
    obtain ⟨a,ha,ua⟩ := sig.2.2.2 f ff
    exact ⟨a,(eq a).mp ha,(toUn ff).mpr ua⟩

end IU841.Link
