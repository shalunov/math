import IU4101FullBankDiagonal
import IU4101RichBanks
import IU4101ScheduledCut
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101CodedForce IU4101InternalDiagonal
universe u
variable {V : Type u} [Membership V V]

/-- The index table, payload universe and padding value are fixed *before*
varying the top bank over the full nonempty power set. -/
structure Supply (w a L c I G A U d Slots : V) : Prop where
  banks : fam G (el a)
  steps : ∀ i C, val G i C → ∃ R, past G i R ∧ GroundHierarchyStep w L i R C
  distinct : ∀ i C, val G i C → Distinct C
  top : val G c A
  inside : ∀ i C, val G i C → sub C U
  pad : d ∈ U
  schedule : CutSlots w I Slots

theorem supply {w a L c I Slots : V} (H : ZF V) (ac : IU4101.ChoiceInside V)
    (hw : omega w) (ha : ord a) (lad : ladder w a L)
    (ca : c ∈ a) (slots : CutSlots w I Slots) :
    ∃ G A U d, Supply w a L c I G A U d Slots := by
  obtain ⟨G,gg,steps⟩ := ground_hierarchy H ha lad
  have two := all_ground_banks_distinct H ac hw ha lad gg steps
  obtain ⟨A,top⟩ := total gg ca
  obtain ⟨d,_,hd,_,_⟩ := two c A top
  obtain ⟨R,hR⟩ := rangeSetExists H G
  have ran : RangeSet G R := (hR R).mpr rfl
  obtain ⟨U,hU⟩ := H.2.2.2.2.1 R
  have cover : ∀ i C, val G i C → sub C U :=
    fun i C v x h => (hU x).mpr ⟨C,(ran C).mpr ⟨i,v⟩,h⟩
  exact ⟨G,A,U,d,gg,steps,two,top,cover,cover c A top d hd,slots⟩

theorem Supply.all_subsets {w a L c I G A U d Slots S : V}
    (sp : Supply w a L c I G A U d Slots) (H : ZF V) (ac : IU4101.ChoiceInside V)
    (hw : omega w) (ha : ord a) (space : SpacedLadders w a L)
    (sc : succ c I) (live : Live A S) :
    ∃ B T P J : V, CutBank c I G S B ∧ RichBanks w I L B ∧
      CutCollapse w U Slots d B T P J ∧ Frame P J ∧ (∃ p, p ∈ P) ∧
      (∃ f, maps f w U ∧ ∀ n x, val f n x → val T n x) ∧
      ∀ i h C x, val Slots i h → val B i C → x ∈ C →
        ∀ p, p ∈ P → ∃ q, q ∈ P ∧ Below J q p ∧ ∃ j n, val h j n ∧ val q n x := by
  obtain ⟨B,hB⟩ := cut_bank_exists H ha (typed sp.banks sp.top).1 sc sp.banks S
  have cut := (hB B).mpr rfl
  have occ : ∀ i C, val G i C → ¬ void C := by
    intro i C ic z
    obtain ⟨x,_,hx,_,_⟩ := sp.distinct i C ic
    exact z x hx
  have cover : ∀ i C, val B i C → sub C U := by
    intro i C ic
    obtain ⟨K,ik,ck⟩ := cut.full sp.top live.1 ic
    exact fun x xc => sp.inside i K ik x (ck x xc)
  obtain ⟨T,P,J,h,f,range⟩ := cut_collapse H ac hw sp.schedule sp.pad cut.1
    cover (cut.live occ live.2)
  exact ⟨B,T,P,J,cut,cut.rich H ha space sp.banks sp.steps sp.top live.1,
    h,h.frame,h.start hw,f,range⟩

#print axioms supply
#print axioms Supply.all_subsets
end IU4101InternalCollapse
