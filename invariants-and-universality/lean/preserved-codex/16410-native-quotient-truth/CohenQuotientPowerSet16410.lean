import CohenOrdinaryFilterTruth16410

/-! Power Set on the same Cohen name quotient. All candidate subset
names are bounded by an actual ground powerset of a ground product.
No ambient powerset or assumed quotient ZFC is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

namespace IU16410.CohenRealization.BinaryNames
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}}

private theorem product_entry {B P T : V.obj} (h : V.Product B P T) (u p : V.obj) :
    V.atPair T u p ↔ V.mem u B ∧ V.mem p P := by
  refine (h _).trans ⟨?_,fun e => ⟨u,p,e.1,e.2,rfl⟩⟩
  rintro ⟨x,y,hx,hy,eq⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  exact ⟨hx,hy⟩

/-- Strip an actual separation name to the ground entry-product bound,
without replacing any of its name reads. This is ground Separation on
the product, not a new proof of separation in the quotient. -/
theorem bounded_separation_name (V : ZFCModel.{0}) (P a T : V.obj)
    (prod : V.Product (childBound V a) P T) (φ : Formula) (s : Nat → V.obj) :
    ∃ n, V.mem n (V.power T) ∧ ∀ u p, V.atPair n u p ↔ SeparationEntry V P a u p φ s := by
  obtain ⟨b,hb⟩ := cohen_separation_name V P a φ s
  obtain ⟨n,hn⟩ := V.cut T (V.env b) _ (D.atom V 0 1)
  have cut (z : V.obj) : V.mem z n ↔ V.mem z T ∧ V.mem z b := hn z
  refine ⟨n,(V.laws.power_spec _ _).mpr (fun z hz => ((cut z).mp hz).1),fun u p => ?_⟩
  constructor
  · intro e
    exact (hb u p).mp ((cut _).mp e).2
  · intro e
    obtain ⟨t,pt,et⟩ := e.1
    exact (cut _).mpr ⟨(product_entry prod _ _).mpr ⟨childBound_has et,pt.1⟩,(hb _ _).mpr e⟩

/-- The name normalization needed for Power Set. A genuine internal
subset has a representative in the single ground powerset of the
entry product of the old name, even if its initial representative did not. -/
theorem subset_name_bounded (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) {P a b T : V.obj}
    (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    (prod : V.Product (childBound V a) P T)
    (subset : ∀ z : g.Domain, g.mem z (g.name b) → g.mem z (g.name a)) :
    ∃ n, V.mem n (V.power T) ∧ g.name n = g.name b := by
  obtain ⟨n,small,names⟩ := bounded_separation_name V P a T prod (.mem 0 1) (V.env b)
  refine ⟨n,small,(cohen_quotient_extensional cover g _ _).mp (fun z => ?_)⟩
  constructor
  · intro hn
    obtain ⟨u,p,hp,e,rfl⟩ := (g.members z n).mp hn
    have coded : CodeMember V P p u b := ((names u p).mp e).2
    have witnessed : Member (addOrder V) {r | F.holds r} u b :=
      ⟨p,hp,(codeMember_iff cover hP (F.condition _ hp)).mp coded⟩
    exact witnessed
  · intro hm
    obtain ⟨u,t,ht,et,rfl⟩ := (g.members z a).mp (subset z hm)
    change Member (addOrder V) {r | F.holds r} u b at hm
    obtain ⟨q,hq,atB⟩ := hm
    obtain ⟨p,hp,tp,qp⟩ := F.directed t q ht hq
    have valid := F.condition _ hp
    have ep : IU11121.Forcing.Refines (addOrder V) p q := ⟨valid,F.condition _ hq,qp⟩
    have readA : Reads V P p u a :=
      ⟨t,⟨(hP _).mpr valid,(hP _).mpr (F.condition _ ht),tp⟩,et⟩
    have codeB := (codeMember_iff cover hP valid).mpr (atB.mono ep)
    exact (g.members _ _).mpr ⟨u,p,hp,(names _ _).mpr ⟨readA,codeB⟩,rfl⟩

/-- Finite syntax for the inclusive subset relation, on the original
membership language and the real pair of name representatives. -/
abbrev subsetOnNames : Formula := Syntax.subset 0 1

def PowerEntry (V : ZFCModel.{0}) (P C a n p : V.obj) : Prop :=
  V.mem n C ∧ V.mem p P ∧ CodeForces V P (push n (V.env a)) subsetOnNames p

private theorem dPowerEntry (V : ZFCModel.{0}) (P C a n p : Nat) :
    V.D (fun s => PowerEntry V (s P) (s C) (s a) (s n) (s p)) := by
  unfold PowerEntry
  refine (D.atom V n C).both ((D.atom V p P).both ?_)
  apply (dCodeForces V subsetOnNames P p (fun | 0 => n | _+1 => a)).congr
  intro e
  have eq : (fun i => e ((fun | 0 => n | _+1 => a) i)) = push (e n) (V.env (e a)) := by
    funext i
    cases i <;> rfl
  rw [eq]

/-- The canonical power name lives in the ground. Its candidate first
coordinates run only over the ground powerset of the entry product. -/
theorem cohen_power_name (V : ZFCModel.{0}) (P a : V.obj) :
    ∃ T n, V.Product (childBound V a) P T ∧
      ∀ w p, V.atPair n w p ↔ PowerEntry V P (V.power T) a w p := by
  obtain ⟨T,hT⟩ := V.cartesian (childBound V a) P
  let C := V.power T
  let e := push P (push C (V.env a))
  obtain ⟨n,hn⟩ := bounded_name V C P e (fun s => PowerEntry V (s 2) (s 3) (s 4) (s 0) (s 1))
    (dPowerEntry V 5 6 7 0 1) (fun _ _ h => ⟨h.1,h.2.1⟩)
  exact ⟨T,n,hT,hn⟩

/-- The exact Power Set axiom, both inclusions, in the old concrete
quotient with the same actual supplied Cohen filter. -/
theorem cohen_quotient_power_set (cover : TransitiveCover V) {F : GenericFilter V}
    (g : GenericOnAdd F) (x : g.Domain) :
    ∃ b : g.Domain, ∀ z, g.mem z b ↔ ∀ w, g.mem w z → g.mem w x := by
  refine Quotient.inductionOn x ?_
  intro raw
  obtain ⟨P,hP⟩ := V.poset
  obtain ⟨T,n,hT,read⟩ := cohen_power_name V P raw
  refine ⟨g.name n,fun z => (g.members z n).trans ?_⟩
  constructor
  · rintro ⟨w,p,hp,m,rfl⟩
    have code := ((read _ _).mp m).2.2
    have sat := (truth_by_code cover hP g subsetOnNames (push w (V.env raw))).mpr ⟨p,hp,code⟩
    exact sat
  · refine Quotient.inductionOn z ?_
    intro b sub
    obtain ⟨w,bound,eq⟩ := subset_name_bounded cover g hP hT sub
    have sub' : ∀ v, g.mem v (g.name w) → g.mem v (g.name raw) := by
      intro v h
      exact sub v (Eq.mp (congrArg (fun t : g.Domain => g.mem v t) eq) h)
    have sat : subsetOnNames.holds g.mem (g.name ∘ push w (V.env raw)) := sub'
    obtain ⟨p,hp,code⟩ := (truth_by_code cover hP g subsetOnNames (push w (V.env raw))).mp sat
    exact ⟨w,p,hp,(read _ _).mpr ⟨bound,(hP _).mpr (F.condition _ hp),code⟩,eq⟩

/-- The closed Power Set sentence in the original formula syntax. -/
def powerSetSentence : Formula :=
  .all (Syntax.ex (.all (Syntax.iffF (.mem 0 1) (Syntax.subset 0 2))))

theorem cohen_power_set_sentence (cover : TransitiveCover V) (F : GenericFilter V) :
    let g := ordinary_cohen_filter_is_truth_ready cover F
    ∀ s : Nat → g.Domain, powerSetSentence.holds g.mem s := by
  let g := ordinary_cohen_filter_is_truth_ready cover F
  change ∀ s : Nat → g.Domain, powerSetSentence.holds g.mem s
  intro s a no
  obtain ⟨b,hb⟩ := cohen_quotient_power_set cover g a
  apply no b
  intro z k
  exact k (hb z).mp (hb z).mpr

end IU16410.CohenRealization.BinaryNames

#print axioms IU16410.CohenRealization.BinaryNames.bounded_separation_name
#print axioms IU16410.CohenRealization.BinaryNames.subset_name_bounded
#print axioms IU16410.CohenRealization.BinaryNames.cohen_power_name
#print axioms IU16410.CohenRealization.BinaryNames.cohen_quotient_power_set
#print axioms IU16410.CohenRealization.BinaryNames.cohen_power_set_sentence
