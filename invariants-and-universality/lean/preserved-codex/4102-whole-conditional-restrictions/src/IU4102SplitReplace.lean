import IU4102NativeTypedSections
import IU4102JointLiftTests
import IU4102EqualAtLimit
import IU4102PrivatePatch
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h f g P r s x y t D T Y Z A B D' T' Y' Z' d : V}

def OffSplit (k D Y : V) : Prop := ∀ r, r ≠ k → ∀ g, val D r g ↔ val Y r g

def offSplitF (k D Y : Nat) : F :=
  .all (.imp (.imp (.eq 0 (k+1)) .bot)
    (.all (iffF (valF (D+2) 1 0) (valF (Y+2) 1 0))))

theorem offSplitS (s : Nat → V) (k D Y : Nat) :
    sat (offSplitF k D Y) s ↔ OffSplit (s k) (s D) (s Y) := by
  simp only [offSplitF,OffSplit,sat,iffS,valS,Ne,Not,push]

theorem OffSplit.symm (off : OffSplit k D Y) : OffSplit k Y D :=
  fun r ne g => (off r ne g).symm

theorem OffSplit.atLimit (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (dx : D ∈ X) (yx : Y ∈ X)
    (approx : ∀ d, d ∈ w → ∃ D' Y', D' ∈ X ∧ Y' ∈ X ∧
      Near w I z o N d D' D ∧ Near w I z o N d Y' Y ∧ OffSplit k D' Y') :
    OffSplit k D Y := by
  intro r ne
  by_cases ra : r ∈ a
  · apply chart.equalAtLimit H hw num bank ra dx yx
    intro l lw
    obtain ⟨D',Y',dx',yx',nd,ny,off⟩ := approx _ lw
    exact ⟨D',Y',dx',yx',nd,ny,off _ ne⟩
  exact fun _ => iff_of_false (fun h => ra (typed ((chart.space _).mp dx).family h).1)
    (fun h => ra (typed ((chart.space _).mp yx).family h).1)

/-- The first projection gives a pair consisting of an old typed chart
code and a fresh label stream. The second gives the new typed code. -/
def ReplaceCodes (w I z o k h f V₀ V₁ u v P : V) : Prop :=
  ∀ t, t ∈ P ↔ maps t w w ∧ ∃ r s x y D T Y Z,
    val u t r ∧ val v t y ∧ val u r s ∧ val v r x ∧
    val V₀ s D ∧ val V₁ s T ∧ val V₀ y Y ∧ val V₁ y Z ∧
    OffSplit k D Y ∧ OffSplit k T Z ∧ LabelRead w I z o k h Y x ∧ LabelRead w I z o k f Z x

theorem replaceCodes (H : ZF V) (w I z o k h f V₀ V₁ u v : V) :
    ∃ P, ReplaceCodes w I z o k h f V₀ V₁ u v P := by
  obtain ⟨R,rs⟩ := graphSpace H w w
  obtain ⟨P,read⟩ := sep H R (fun t => ∃ r s x y D T Y Z,
    val u t r ∧ val v t y ∧ val u r s ∧ val v r x ∧
    val V₀ s D ∧ val V₁ s T ∧ val V₀ y Y ∧ val V₁ y Z ∧
    OffSplit k D Y ∧ OffSplit k T Z ∧ LabelRead w I z o k h Y x ∧ LabelRead w I z o k f Z x)
    (ex <| ex <| ex <| ex <| ex <| ex <| ex <| ex <|
      both (valF 9 8 7) <| both (valF 10 8 4) <| both (valF 9 7 6) <| both (valF 10 7 5) <|
      both (valF 11 6 3) <| both (valF 12 6 2) <| both (valF 11 4 1) <| both (valF 12 4 0) <|
      both (offSplitF 17 3 1) <| both (offSplitF 17 2 0) <|
      both (labelReadF 13 14 15 16 17 18 1 5) (labelReadF 13 14 15 16 17 19 0 5))
    (push u (push v (push V₀ (push V₁ (push w (push I (push z (push o (push k (push h fun _ => f))))))))))
    (by intro; simp only [exS,andS,valS,offSplitS,labelReadS,push])
  exact ⟨P,fun t => (read t).trans (and_congr (rs t) Iff.rfl)⟩

theorem ReplaceCodes.read (prod : StreamProduct w u v)
    (graphs : RawChart w X V₀ V₁) (spec : ReplaceCodes w I z o k h f V₀ V₁ u v P)
    (tp : t ∈ P) (tr : val u t r) (ty : val v t y) (rs : val u r s) (rx : val v r x)
    (sd : val V₀ s D) (st : val V₁ s T) (yy : val V₀ y Y) (yz : val V₁ y Z) :
    OffSplit k D Y ∧ OffSplit k T Z ∧ LabelRead w I z o k h Y x ∧ LabelRead w I z o k f Z x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,tr',ty',rs',rx',sd',st',yy',yz',ok⟩ := (spec _).mp tp
  cases unique prod.fst tr tr'
  cases unique prod.snd ty ty'
  cases unique prod.fst rs rs'
  cases unique prod.snd rx rx'
  cases unique graphs.1 sd sd'
  cases unique graphs.2 st st'
  cases unique graphs.1 yy yy'
  cases unique graphs.2 yz yz'
  exact ok

theorem ReplaceCodes.closed (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ka : k ∈ a) (prod : StreamProduct w u v)
    (spec : ReplaceCodes w I z o k h f V₀ V₁ u v P)
    (gh : maps h w w) (gf : maps f w w) : ClosedCodes w P := by
  obtain ⟨Q,tie⟩ := tieDomain H w I z o k h f V₀ V₁ u v
  have cl := tie.closedAtSplit H hw num bank chart full ka prod gh gf
  refine ⟨fun _ h => ((spec _).mp h).1,?_⟩
  intro t gt approx
  obtain ⟨r,tr⟩ := total prod.fst gt
  obtain ⟨y,ty⟩ := total prod.snd gt
  obtain ⟨s,rs⟩ := total prod.fst (typed prod.fst tr).2
  obtain ⟨x,rx⟩ := total prod.snd (typed prod.fst tr).2
  obtain ⟨D,sd⟩ := total full.graphs.1 (typed prod.fst rs).2
  obtain ⟨T,st⟩ := total full.graphs.2 (typed prod.fst rs).2
  obtain ⟨Y,yy⟩ := total full.graphs.1 (typed prod.snd ty).2
  obtain ⟨Z,yz⟩ := total full.graphs.2 (typed prod.snd ty).2
  obtain ⟨q,qx,qy⟩ := prod.pair _ _ (typed prod.snd rx).2 (typed prod.snd ty).2
  have hit (d : V) (dw : d ∈ w) :
      ∃ q' D' T' Y' Z', q' ∈ Q ∧ SameWord q' q d ∧ D' ∈ X ∧ T' ∈ X ∧ Y' ∈ X ∧ Z' ∈ X ∧
        OffSplit k D' Y' ∧ OffSplit k T' Z' ∧
        (Near w I z o N d D' D ∧ Near w I z o N d T' T) ∧
        (Near w I z o N d Y' Y ∧ Near w I z o N d Z' Z) := by
    obtain ⟨t',tp,tt⟩ := approx _ dw
    obtain ⟨_,r',s',x',y',D',T',Y',Z',tr',ty',rs',rx',sd',st',yy',yz',od,ot,labels⟩ :=
      (spec _).mp tp
    obtain ⟨rr,word⟩ := (prod.prefixEq _ _ _ _ _ _ _ tr' ty' tr ty dw).mp tt
    obtain ⟨ss,xx⟩ := (prod.prefixEq _ _ _ _ _ _ _ rs' rx' rs rx dw).mp rr
    obtain ⟨q',qx',qy'⟩ := prod.pair _ _ (typed prod.snd rx').2 (typed prod.snd ty').2
    exact ⟨q',D',T',Y',Z',(tie _).mpr ⟨(typed prod.fst qx').1,x',y',Y',Z',qx',qy',yy',yz',labels⟩,
      (prod.prefixEq _ _ _ _ _ _ _ qx' qy' qx qy dw).mpr ⟨xx,word⟩,
      (typed full.graphs.1 sd').2,(typed full.graphs.2 st').2,
      (typed full.graphs.1 yy').2,(typed full.graphs.2 yz').2,od,ot,
      full.keep _ _ _ _ _ _ _ sd' st' sd st dw ss,full.keep _ _ _ _ _ _ _ yy' yz' yy yz dw word⟩
  have live := cl.2 q (typed prod.fst qx).1 (by
    intro d dw
    obtain ⟨q',_,_,_,_,hq,eq,_⟩ := hit _ dw
    exact ⟨q',hq,eq⟩)
  refine (spec _).mpr ⟨gt,r,s,x,y,D,T,Y,Z,tr,ty,rs,rx,sd,st,yy,yz,?_,?_,
    tie.read prod full.graphs live qx qy yy yz⟩
  · apply OffSplit.atLimit H hw num bank chart (typed full.graphs.1 sd).2 (typed full.graphs.1 yy).2
    intro d dw
    obtain ⟨_,D',_,Y',_,_,_,dx,_,yx,_,od,_,n₀,n₁⟩ := hit _ dw
    exact ⟨D',Y',dx,yx,n₀.1,n₁.1,od⟩
  apply OffSplit.atLimit H hw num bank chart (typed full.graphs.2 st).2 (typed full.graphs.2 yz).2
  intro d dw
  obtain ⟨_,_,T',_,Z',_,_,_,tx,_,zx,_,ot,n₀,n₁⟩ := hit _ dw
  exact ⟨T',Z',tx,zx,n₀.2,n₁.2,ot⟩

theorem ReplaceCodes.cover (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ka : k ∈ a) (prod : StreamProduct w u v)
    (spec : ReplaceCodes w I z o k h f V₀ V₁ u v P)
    (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (r : V) (gr : maps r w w) :
    ∃ t, t ∈ P ∧ val u t r := by
  obtain ⟨s,rs⟩ := total prod.fst gr
  obtain ⟨x,rx⟩ := total prod.snd gr
  obtain ⟨D,sd⟩ := total full.graphs.1 (typed prod.fst rs).2
  obtain ⟨T,st⟩ := total full.graphs.2 (typed prod.fst rs).2
  obtain ⟨dx,tx,seed⟩ := (full.exactRange D T).mp ⟨s,sd,st⟩
  obtain ⟨_,ch₀⟩ := splitChart H hw num chart.space dx k gh.labels
  obtain ⟨_,ch₁⟩ := splitChart H hw num chart.space tx k gf
  obtain ⟨Y,xy⟩ := total ch₀.chart (typed prod.snd rx).2
  obtain ⟨Z,xz⟩ := total ch₁.chart (typed prod.snd rx).2
  have good := ch₀.typedPair H ka ki ij ch₁ mid gh seed xy xz
  obtain ⟨y,yy,yz⟩ := (full.exactRange _ _).mpr
    ⟨(typed ch₀.chart xy).2,(typed ch₁.chart xz).2,good⟩
  obtain ⟨t,tr,ty⟩ := prod.pair _ _ gr (typed full.graphs.1 yy).1
  exact ⟨t,(spec _).mpr ⟨(typed prod.fst tr).1,r,s,x,y,D,T,Y,Z,tr,ty,rs,rx,sd,st,yy,yz,
    fun _ => ch₀.away xy,fun _ => ch₁.away xz,ch₀.produces ka xy,ch₁.produces ka xz⟩,tr⟩

#print axioms replaceCodes
#print axioms ReplaceCodes.closed
#print axioms ReplaceCodes.cover
end IU4102.Native
