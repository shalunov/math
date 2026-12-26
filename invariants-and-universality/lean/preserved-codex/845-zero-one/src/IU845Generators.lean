import IU845EventSpace
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

def Opens (w C A : M) := Sub A C ∧ ∀ x, x ∈ₘ A → ∃ n, n ∈ₘ w ∧
  ∀ y, y ∈ₘ C → MatchBits n x y → y ∈ₘ A

def Tree (w p : M) := ∃ n a, n ∈ₘ w ∧ Sub a n ∧ OP n a p

theorem openGenerated (Z : ZF M) (hw : Omega w) (pc : Power w C)
    (code : Graph f (Tree w) (fun i => i ∈ₘ w)) (inj : InjectiveGraph f)
    (op : Opens w C A) (sig : Sigma w C D')
    (gen : ∀ n r B, n ∈ₘ w → r ∈ₘ C → Cylinder C n r B → B ∈ₘ D') : A ∈ₘ D' := by
  let R (i B : M) := ∃ n r p, OP n r p ∧ At f p i ∧ Cylinder C n r B ∧ Sub B A
  let P (i x : M) := ∃ B, R i B ∧ x ∈ₘ B
  apply Z.sigmaSome sig P
  · unfold P R Cylinder MatchBits Sub
    by_formula
  · intro i _
    by_cases e : ∃ B, R i B
    · obtain ⟨B,r⟩ := e
      obtain ⟨n,a,p,o',pi,hb,ba⟩ := r
      obtain ⟨m,b,mw,bm,o''⟩ := (code.pair pi).1
      obtain ⟨rfl,rfl⟩ := opInj o' o''
      have ac := (pc a).mpr (fun j ja => Z.transOmega hw n mw j (bm j ja))
      refine ⟨B,gen n a B mw ac hb,fun x => ⟨fun xb =>
        ⟨B,⟨n,a,p,o',pi,hb,ba⟩,xb⟩,?_⟩⟩
      rintro ⟨T,⟨l,t,q,ot,qi,ct,_⟩,xt⟩
      obtain rfl := inj _ _ _ pi qi
      obtain ⟨rfl,rfl⟩ := opInj o' ot
      exact (hb x).mpr ((ct x).mp xt)
    obtain ⟨z,ez,_⟩ := hw.1.1
    have d : Diff C C z := fun x => iff_of_false (ez x) (fun h => h.2 h.1)
    exact ⟨z,sig.2.2.1 _ _ sig.2.1 d,fun x =>
      iff_of_false (ez x) (fun ⟨B,r,_⟩ => e ⟨B,r⟩)⟩
  · intro x
    constructor
    · intro xa
      obtain ⟨n,nw,hx⟩ := op.2 x xa
      obtain ⟨r,hr⟩ := Z.hasInter x n
      obtain ⟨p,op'⟩ := Z.hasOP n r
      obtain ⟨i,pi⟩ := code.get (x := p) ⟨n,r,nw,fun j h => ((hr j).mp h).2,op'⟩
      obtain ⟨B,hb⟩ := Z.cylinder C n r
      have rx : MatchBits n r x := fun j jn => (hr j).trans (and_iff_left jn)
      refine ⟨i,(code.pair pi).2,B,⟨n,r,p,op',pi,hb,?_⟩,(hb x).mpr ⟨op.1 _ xa,rx⟩⟩
      intro t tb
      obtain ⟨tc,m⟩ := (hb t).mp tb
      exact hx t tc (fun j jn => (rx j jn).symm.trans (m j jn))
    · exact fun ⟨_,_,_,⟨_,_,_,_,_,_,ba⟩,xb⟩ => ba x xb

theorem sigmaIn (Z : ZF M) (s : IU844.SigmaAlgebra w C D') : Sigma w C D' := by
  refine ⟨s.2.1,s.1,?_,?_⟩
  · intro A B ha d
    obtain ⟨X,dx,xd⟩ := s.2.2.1 A ha
    exact Z.ext X B (fun i => (dx i).trans (d i).symm) ▸ xd
  intro f A mf un
  obtain ⟨B,u,bd⟩ := s.2.2.2 f (maps.mp mf)
  have eq : B = A := by
    refine Z.ext B A (fun x => (u x).trans (Iff.trans ?_ (un x).symm))
    exact ⟨fun ⟨i,T,_,it,xt⟩ => ⟨i,T,it,xt⟩,
      fun ⟨i,T,it,xt⟩ => ⟨i,T,(Graph.pair mf it).1,it,xt⟩⟩
  exact eq ▸ bd

theorem sigmaOut (Z : ZF M) (s : Sigma w C D') : IU844.SigmaAlgebra w C D' := by
  refine ⟨s.2.1,s.1,?_,?_⟩
  · intro A ha
    obtain ⟨B,d⟩ := Z.hasDiff C A
    exact ⟨B,d,s.2.2.1 A B ha d⟩
  intro f mf
  have g := maps.mpr mf
  obtain ⟨A,ha⟩ := Z.sep C (fun x => ∃ i T, At f i T ∧ x ∈ₘ T) (by
    change D (fun v : Fin 1 → M => ∃ i T, At f i T ∧ v 0 ∈ₘ T)
    by_formula)
  have u : SeqUnion f A := by
    intro x
    refine (ha x).trans ⟨And.right,fun k => ⟨?_,k⟩⟩
    obtain ⟨i,T,it,xt⟩ := k
    exact s.1 T (Graph.pair g it).2 x xt
  exact ⟨A,fun x => (u x).trans ⟨fun ⟨i,T,it,xt⟩ => ⟨i,T,(Graph.pair g it).1,it,xt⟩,
    fun ⟨i,T,_,it,xt⟩ => ⟨i,T,it,xt⟩⟩,s.2.2.2 f A g u⟩

theorem events (Z : ZF M) (hw : Omega w) (pc : Power w C)
    (code : Graph f (Tree w) (fun i => i ∈ₘ w)) (inj : InjectiveGraph f)
    (gen : IU844.GeneratedBy w C D' (Opens w C)) :
    ∀ A, A ∈ₘ D' ↔ Borel w C A := by
  intro A
  constructor
  · intro ad
    refine ⟨gen.1.2.1 _ ad,?_⟩
    intro S hs c
    exact gen.2.2 S (sigmaOut Z hs) (fun _ op => openGenerated Z hw pc code inj op hs c) A ad
  · intro ha
    apply ha.2 D' (sigmaIn Z gen.1)
    intro n r B nw _ cb
    apply gen.2.1
    refine ⟨fun x h => ((cb x).mp h).1,?_⟩
    intro x xb
    exact ⟨n,nw,fun y yc t => (cb y).mpr ⟨yc,fun i hi =>
      (((cb x).mp xb).2 i hi).trans (t i hi)⟩⟩
end IU845.Join
