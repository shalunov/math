import IU892GDelta
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N cp)
open IU821FO (OpenAt AllOpen Cyl)
universe u
variable {X : Type u} [L.Structure X] {w c d mu f a b u v : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w)
local notation "B" => native Z hw
local notation "Tape" => IU823FO.Real B

include Z hw hc in
theorem reads_of_continuous (hd : GD d c w) (h : ContinuousOn f d c w) :
    ReadsWords f c w := by
  intro s a b hs r p
  have op : OpenIn a c w := ⟨fun x hx => ((r _).mp hx).1,fun x hx =>
    ⟨s,hs,((r x).mp hx).2,fun y hy e => (r _).mpr ⟨hy,e⟩⟩⟩
  obtain ⟨t,ht,k⟩ := h a b op p
  exact k.borel Z (hd.borel Z hw hc) (open_borel Z hw hc ht)

include Z hw hc in
theorem pull_countable_open {P : N B → X → Prop}
    (ad : AD w) (hd : GD d c w) (hf : MapTo f d c) (h : ContinuousOn f d c w)
    (q : Family B P) (o : ∀ i t, Region c (P i) t → OpenIn t c w)
    (e : Region c (fun x => ∀ i, P i x) a) (pre : Pre f a b) :
    GD b c w := by
  obtain ⟨g,hg,r⟩ := row_graph Z hw (P:=P) q c
  obtain ⟨l,hl⟩ := Z.collect hg
  obtain ⟨z,hz⟩ := pre_exists Z hf.1 l
  obtain ⟨k,hk,_,t⟩ := pull_sequence Z hf hg hl hz
  refine rel_meet Z hw hc ad hd hk ?_ (fun x => ?_)
  · intro i y ey
    obtain ⟨s,es,m⟩ := t i y ey
    exact h s y (o _ _ (r ⟨i,hg.domain es⟩ s es)) m
  constructor
  · intro hx
    obtain ⟨y,fy,hy⟩ := (pre _).mp hx
    refine ⟨hf.1.domain fy,fun i v hi ev => ?_⟩
    obtain ⟨s,es,m⟩ := t i v ev
    exact (m.eval hf fy).mpr ((r ⟨i,hi⟩ s es y).mpr ⟨hf.range fy,((e _).mp hy).2 _⟩)
  · rintro ⟨xd,g'⟩
    obtain ⟨y,fy⟩ := hf.total xd
    refine (pre.eval hf fy).mpr ((e y).mpr ⟨hf.range fy,fun i => ?_⟩)
    obtain ⟨v,ev⟩ := hk.2.1 _ i.ok
    obtain ⟨s,es,m⟩ := t _ _ ev
    exact ((r i s es y).mp ((m.eval hf fy).mp (g' _ _ i.ok ev))).2

/-- Upper marginal bound on a subprobability, restricted to the
dyadic thresholds needed in the positive closed carrier. -/
def MarginalBound (mu f c : X) :=
  ∀ (n m : N B) (P : N B → Prop), IU821FO.Card P m → (∀ v, P v → IU821FO.Level n v) →
    ∀ a b, Region c (fun x => P (Cyl (bits Z hw x) n)) a → Pre f a b →
      ∀ j : N B, PositiveAt mu b (1 : N B).v (IU821FO.pow j).v →
        IU821FO.pow n < IU821FO.stretch m j

include hc in
theorem pull_small (hm : Probability mu c w) (hd : GD d c w) (hf : MapTo f d c)
    (h : ContinuousOn f d c w) (bound : MarginalBound Z hw mu f c)
    {E : Tape} (hE : IU821FO.Small E) (r : Region c (ExceptSet Z hw E) a)
    (ha : BorelSet a c w) (p : Pre f a b) : NullBorel mu b c w := by
  have lift := fun {u v} => pull_borel (a:=u) (b:=v) Z hf (hd.borel Z hw hc)
    (reads_of_continuous Z hw hc hd h)
  refine dyadic_null Z hw hm (lift ha p) (fun j pos => ?_)
  obtain ⟨g,hg,q⟩ := row_graph Z hw (P:=fun n x => IU821FO.stage E j n (bits Z hw x))
    (stage_family Z hw E j) c
  obtain ⟨l,hl⟩ := Z.collect hg
  obtain ⟨z,hz⟩ := pre_exists Z hf.1 l
  obtain ⟨k,hk,un,t⟩ := pull_sequence Z hf hg hl hz
  have borel (i v : X) (e : Get k i v) : BorelSet v c w := by
    obtain ⟨u,eu,m⟩ := t _ _ e
    exact lift (stage_borel Z hw hc E j ⟨i,hg.domain eu⟩ (q ⟨i,hg.domain eu⟩ _ eu)) m
  have inc : Increasing k := by
    intro i l' v v' il e e' x hx
    obtain ⟨u,eu,m⟩ := t _ _ e
    obtain ⟨u',eu',m'⟩ := t _ _ e'
    obtain ⟨y,fy,hy⟩ := (m x).mp hx
    let n : N B := ⟨i,hg.domain eu⟩
    let n' : N B := ⟨l',hg.domain eu'⟩
    have s := ((q n _ eu _).mp hy).2
    exact (m'.eval hf fy).mpr ((q n' _ eu' _).mpr
      ⟨hf.range fy,IU821FO.stage_mono (m:=n) (n:=n') (.inr il) _ s⟩)
  have sub : Sub b z := by
    intro x hx
    obtain ⟨y,fy,hy⟩ := (p x).mp hx
    obtain ⟨cy,s⟩ := (r y).mp hy
    obtain ⟨n,st⟩ := (IU821FO.covered E (bits Z hw y) j).mp (s j)
    obtain ⟨u,eu⟩ := hg.2.1 _ n.ok
    exact (hz.eval hf fy).mpr ((hl _).mpr ⟨_,u,n.ok,eu,(q n _ eu _).mpr ⟨cy,st⟩⟩)
  have pos' := hm.mono Z hw (lift ha p) (BorelSet.seq un hk borel) sub pos
  have code := pos'.ratCode hm
  obtain ⟨s,hs,_,_,_,_,_,lim⟩ := hm
  have fm : MapTo k w s := ⟨hk,fun i v e => (hs _).mpr (borel i v e)⟩
  obtain ⟨i,v,e,pv⟩ := (lim k z _ _ fm inc un code).mp pos'
  obtain ⟨u,eu,m⟩ := t _ _ e
  let n : N B := ⟨i,hg.domain eu⟩
  have hit : Region c (fun x => IU821FO.Hit E j n (Cyl (bits Z hw x) n)) u := by
    intro x
    refine (q n _ eu x).trans (and_congr_right fun _ => ?_)
    exact ⟨fun l => ⟨_,rfl,l⟩,IU821FO.from_slice (IU821FO.stageL E j n)⟩
  have gt := bound n (IU821FO.charge E j n) _ (IU821FO.hit_count _ _ _)
    (fun _ s => IU821FO.hit_level s) u v hit m j pv
  exact IU823FO.nlt ((IU821FO.small_iff E).mp hE j n) gt

#print axioms pull_small
#print axioms pull_countable_open
end IU892Transfer
