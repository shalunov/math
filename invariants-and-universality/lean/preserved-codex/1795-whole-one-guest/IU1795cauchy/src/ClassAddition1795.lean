import SequenceAddition1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
variable {C₀ : S.{u}} (q : Seqs p C₀)
variable (L : Classes p q X)

include L in
theorem sumTotal (c : Frame V m) (ha : a ∈ X) (hb : b ∈ X) :
    ∃ d ∈ X, SumOn O U A₁ a b d := by
  obtain ⟨f,hf⟩ := L.repr _ ha
  obtain ⟨g,hg⟩ := L.repr _ hb
  have s := ((L.mem _ ha _).mp hf).1
  have t := ((L.mem _ hb _).mp hg).1
  have fn := q.fn _ s
  have gn := q.fn _ t
  have rel : Relation c (Point U A₁ f g) :=
    fun i z => pointD p (con c (c.down q.inside s)) (con c (c.down q.inside t)) i z
  have maps : MapsTo O U (Point U A₁ f g) := by
    intro i hi
    obtain ⟨x,hx,u⟩ := (fn.2 _ hi).1
    obtain ⟨y,hy,v⟩ := (gn.2 _ hi).1
    obtain ⟨z,hz,w⟩ := (p.sum.2 _ ((prodPair p.pairs).mpr ⟨hx,hy⟩)).1
    have det (d) (r : Point U A₁ f g i d) : pairSet (pairSet x y) d ∈ A₁ := by
      obtain ⟨_,_,u',_,_,v',h⟩ := r
      exact (shift (pairSet_congr (unique fn u u') (unique gn v v'))).mpr h
    exact ⟨⟨_,hz,_,hx,u,_,hy,v,w⟩,fun _ _ _ _ l r => unique p.sum (det _ l) (det _ r)⟩
  obtain ⟨h,hh,hn,r⟩ := rel.graph p.omega p.space maps
  have u : SumRep O U A₁ f g h := fun _ hi _ hz => (r _ hi _ hz).mp
  obtain ⟨d,hd,v,_⟩ := realize p q L hh hn (sumRepLimit p q s t hn u)
  exact ⟨_,hd,_,hf,_,hg,_,v,u⟩

theorem addition (c : Frame V m) (hp : P₀ ∈ V) (sq : squareSet X P₀) :
    ∃ Y ∈ V, SetFunction P₀ X Y ∧
      ∀ a b d, pairSet (pairSet a b) d ∈ Y → L.val d = L.val a + L.val b := by
  let r := fun (t z : S.{u}) => ∃ a ∈ X, ∃ b ∈ X, t.Equiv (pairSet a b) ∧ SumOn O U A₁ a b z
  have rel : Relation c r := fun l d => (con c L.inside).some ((con c L.inside).some
    ((l.wk.wk.eq ((var c).wk.pair (var c))).and (sumD p (var c).wk (var c) d.wk.wk)))
  have det (a) (ha : a ∈ X) (b) (hb : b ∈ X) (z) (hz : z ∈ X) (x) (u : x.Equiv (pairSet a b))
      (s : r x z) : L.val z = L.val a + L.val b := by
    obtain ⟨i,hi,j,hj,k,v⟩ := s
    obtain ⟨l,t⟩ := groundPair_inj (u.symm.trans k)
    rw [(faithful p q L ha hi).mp l,(faithful p q L hb hj).mp t]
    exact sumVal p q L hi hj hz v
  have maps : MapsTo P₀ X r := by
    intro x hx
    obtain ⟨a,ha,b,hb,u⟩ := (sq _).mp hx
    obtain ⟨d,hd,h⟩ := sumTotal p q L c ha hb
    exact ⟨⟨_,hd,_,ha,_,hb,u,h⟩,fun _ hl _ hr l t =>
      (faithful p q L hl hr).mpr ((det _ ha _ hb _ hl _ u l).trans (det _ ha _ hb _ hr _ u t).symm)⟩
  obtain ⟨Y,hY,fn,h⟩ := rel.graph hp L.inside maps
  refine ⟨_,hY,fn,fun a b d e => ?_⟩
  obtain ⟨hx,hd⟩ := typed fn e
  obtain ⟨ha,hb⟩ := (prodPair sq).mp hx
  exact det _ ha _ hb _ hd _ (.refl _) ((h _ hx _ hd).mp e)

end IU1795.Ordinary.Cauchy
end
