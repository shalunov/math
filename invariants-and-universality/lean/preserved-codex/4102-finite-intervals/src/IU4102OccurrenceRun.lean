import IU4102OccurrencePlan
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- The transcript keeps both the named descendant graph and the raw
placement. Its three channels and all its projections live in the model. -/
structure OccurrenceRun (w a L C E W P A G K M X z U J N F₀ F₁ F₂ f : V) : Prop where
  domain : ∀ p, p ∈ U ↔ RankedCode C a p
  names : graph J (history w) (el w)
  injective : inj J
  unfolds : fam N (row C a)
  namesAt : ∀ x b, val N x b ↔ row C a x ∧ CanonicalUnfoldedAt w a L C U z A J x b
  base : fam F₀ (row C a)
  sym : fam F₁ (row C a)
  paths : fam F₂ (row C a)
  placement : graph f (row C a) (el X)
  read : ∀ x D, val f x D ↔ row C a x ∧ FamilyPlacement w a L W C E A G K M P F₀ F₁ F₂ x D
  plan : ∀ x b I T Base Sym Paths, val N x b → pair b I T →
    val F₀ x Base → val F₁ x Sym → val F₂ x Paths → OccurrencePlan w a L C z T Base Sym Paths

theorem actualOccurrenceRun (H : ZF V) {w a L C E Q W P A G K M X B z : V}
    (hw : omega w) (ha : ord a) (ad : AD w) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedBank w a L C E W P A G K M X B) (zw : z ∈ w) (zz : void z)
    (tr : ∀ i n r, rel L i n r → TripleRank w a z r) :
    ∃ U J N F₀ F₁ F₂ f, OccurrenceRun w a L C E W P A G K M X z U J N F₀ F₁ F₂ f := by
  have slots := allTripleOmegaSlots H hw ha lad zz tr
  obtain ⟨J,gj,ij⟩ := historyIndex H hw ad
  obtain ⟨U,dom⟩ := rankedCodeSet H C a
  obtain ⟨N,gn,en⟩ := actualCanonicalUnfoldedBank H hw lad tw slots zw zz dom b.defaults b.codes gj ij
  have rows (x v : V) (xv : val N x v) :
      ∃ I T, pair v I T ∧ fam T (el a) ∧ ∀ i g, val T i g → RankedRoster w C i g := by
    obtain ⟨_,_,_,I,T,_,pr,_,_,_,_,gt,et⟩ := ((en x v).mp xv).2
    refine ⟨I,T,pr,gt,?_⟩
    intro i g ig
    obtain ⟨_,_,_,rg,_⟩ := (et i g).mp ig
    exact rg
  obtain ⟨Z,ez⟩ := sep H a (void : V → Prop) (voidF 0) (fun _ => w)
    (by intros; simp only [voidS,push])
  obtain ⟨S,es⟩ := sep H a (fun i => ∃ j, succ j i) (ex (succF 0 1)) (fun _ => w)
    (by intros; simp only [exS,succS,push])
  obtain ⟨R,er⟩ := sep H a (lim : V → Prop) (limF 0) (fun _ => w)
    (by intros; simp only [limS,push])
  have src := rowSet tw.1 (show le a a from .inr rfl)
  obtain ⟨F₀,g₀,e₀⟩ := sectionBank (L := L) (D := Z) H false hw zw
    (fun i iz => ((ez i).mp iz).1) src gn rows
  obtain ⟨F₁,g₁,e₁⟩ := sectionBank (L := L) (D := S) H false hw zw
    (fun i is' => ((es i).mp is').1) src gn rows
  obtain ⟨F₂,g₂,e₂⟩ := sectionBank (L := L) (D := R) H true hw zw
    (fun i ir => ((er i).mp ir).1) src gn rows
  have plan (x v I T Base Sym Paths : V) (xv : val N x v) (pr : pair v I T)
      (xb : val F₀ x Base) (xs : val F₁ x Sym) (xp : val F₂ x Paths) :
      OccurrencePlan w a L C z T Base Sym Paths := by
    obtain ⟨_,T',pr',_,types⟩ := rows x v xv
    have e := (pairInj pr' pr).2
    subst T'
    exact occurrencePlanFromSections tw types ez es er
      (e₀ x v I T Base xv pr xb) (e₁ x v I T Sym xv pr xs) (e₂ x v I T Paths xv pr xp)
  obtain ⟨f,gf,ef⟩ := uniformPlacement H hw ha lad tw b src g₀ g₁ g₂ (by
    intro x Base Sym Paths xb xs xp
    obtain ⟨v,xv⟩ := total gn (typed g₀ xb).1
    obtain ⟨I,T,pr,_⟩ := rows x v xv
    exact (plan x v I T Base Sym Paths xv pr xb xs xp).typed)
  exact ⟨U,J,N,F₀,F₁,F₂,f,dom,gj,ij,gn,en,g₀,g₁,g₂,gf,ef,plan⟩

theorem occurrenceReadback (H : ZF V)
    {w a L C E Q W P A G K M X B z U J N F₀ F₁ F₂ f x D Y : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedBank w a L C E W P A G K M X B) (zz : void z)
    (tr : ∀ i n r, rel L i n r → TripleRank w a z r)
    (run : OccurrenceRun w a L C E W P A G K M X z U J N F₀ F₁ F₂ f)
    (xd : val f x D) (dy : val B D Y) :
    ∃ h V' I T p Base Sym Paths,
      UnfoldedRecords w a L C E z x A U h V' I T p ∧ OccurrencePlan w a L C z T Base Sym Paths ∧
      (∀ i, i ∈ a → ∃ R raw out, past Y i R ∧ val D i raw ∧ val Y i out ∧
        RankedRoster w C i out ∧ CausalPlacementValue w a L W C E A G K M P Base Sym Paths i R raw out) ∧
      (∀ i, i ∈ a → void i → ∀ g, val T i g → val Y i g) ∧
      (∀ i, i ∈ a → lim i → ∀ r, val D i r → DigitRow w L T z i r) := by
  obtain ⟨cx,Base,Sym,Paths,xb,xs,xp,placed⟩ := (run.read x D).mp xd
  obtain ⟨v,xv⟩ := total run.unfolds cx
  obtain ⟨h,V',I,T,p,pr,rec⟩ := canonicalRecords H hw ha lad tw (allTripleOmegaSlots H hw ha lad zz tr)
    zz run.domain run.names run.injective cx ((run.namesAt x v).mp xv).2
  have plan := run.plan x v I T Base Sym Paths xv pr xb xs xp
  have stages := placedStages H ha b plan.typed placed dy
  refine ⟨h,V',I,T,p,Base,Sym,Paths,rec,plan,stages,?_,?_⟩
  · intro i ia zi g ig
    obtain ⟨_,d,o,_,_,io,_,cv⟩ := stages i ia
    rcases cv with ⟨e,_⟩|⟨_,⟨_,id',do'⟩|⟨j,_,_,_,_,_,_,sj,_⟩|⟨li,_⟩⟩
    · exact (noSelfMem H a (e ▸ ia)).elim
    · have e := unique rec.alphabet.1 ((plan.zero i d).mp id').2 ig
      exact (do'.symm.trans e) ▸ io
    · exact (zi j (succMem sj)).elim
    · exact (li.1 zi).elim
  · intro i ia li r ir
    obtain ⟨_,d,_,_,id',_,_,cv⟩ := stages i ia
    have e := unique ((b.raw D).mp (typed run.placement xd).2).family id' ir
    subst d
    rcases cv with ⟨e,_⟩|⟨_,⟨zi,_⟩|⟨j,_,_,_,_,_,_,sj,_⟩|⟨_,rp,_⟩⟩
    · exact (noSelfMem H a (e ▸ ia)).elim
    · exact (li.1 zi).elim
    · exact (li.2 ⟨j,sj⟩).elim
    · exact ((plan.limit i r).mp rp).2

end IU4102.Native
