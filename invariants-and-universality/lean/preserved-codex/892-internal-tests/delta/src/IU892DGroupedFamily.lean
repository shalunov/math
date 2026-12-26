import IU892DGroupedSlice

/-! Build the internal sequence of read banks, one per basic cylinder,
and obtain both streams of choices by the preceding selection rule. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.Grouped
open Paste
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R S J' W K g h v C T D' : M}

def Code (A J W z t H c w i B : M) : Prop :=
  BankAt B w ∧ ∃ s U R, Get W i s ∧ Cylinder U s c ∧ Slice R A J i w ∧
    ReadBank R B z t z U H c w

theorem codeD (A J W z t H c w i B : α) :
    D fun e : α → M => Code (e A) (e J) (e W) (e z) (e t) (e H) (e c) (e w) (e i) (e B) := by
  unfold Code
  apply D.conj; apply D.BankAt; apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply D.Get; apply D.conj; apply D.Cylinder
  apply D.conj; apply sliceD; apply D.ReadBank

theorem family (Z : ZF M) (hw : Omega w) (hW : ListsWords W w)
    (hJ : ListsPairs J w) (inj : InjectiveOn J) (hA : BankAt A w) (z t H c : M) :
    ∃ F, Graph F w ∧ ∀ i B, Get F i B → Code A J W z t H c w i B := by
  refine build Z w (fun e => Code (e (par A)) (e (par J)) (e (par W)) (e (par z))
    (e (par t)) (e (par H)) (e (par c)) (e (par w)) (e fstV) (e sndV)) (by apply codeD) ?_
  intro i hi
  change ∃! B, Code A J W z t H c w i B
  obtain ⟨s,hs⟩ := hW.1.2.1 _ hi
  obtain ⟨U,hU⟩ := Z.cut c (fun e => Sub (e (param s)) (e arg)) (by apply D.sub)
  change Cylinder U s c at hU
  obtain ⟨R,hR⟩ := slice Z hJ inj hA hi
  have rb := hR.bank Z hJ hA hi
  obtain ⟨B,hB,hr⟩ := read_bank Z hw rb z t z U H c
  refine ⟨B,⟨hB,s,U,R,hs,hU,hR,hr⟩,?_⟩
  rintro C ⟨hC,s',U',S,hs',hU',hS,hsb⟩
  have es := hW.1.2.2 _ _ _ hs' hs
  subst s'
  have eu : U' = U := Z.ext fun v => (hU' v).trans (hU v).symm
  subst U'
  have er := hS.unique Z hJ hA hi hR
  subst S
  apply Z.mapExt hC.1 hB.1
  intro k hk g g' hg hg'
  obtain ⟨f,hf⟩ := hR.1.2.1 _ hk
  exact ReadLevels.unique Z (rb.2.1 _ _ hf) (hsb.2 _ _ _ hf hg) (hr.2 _ _ _ hf hg')

theorem select_family (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hP : Prefix P m c w) (hm : Succ m n) (hq : Get P n q) (hem : EmptySet q)
    (hW : ListsWords W w) (hJ : ListsPairs J w) (hA : BankAt A w)
    (hz : EmptySet z) (ht : Avoid.ChildTable t n c) (hH : PowerOf H n c)
    (hF : Graph F w) (code : ∀ i B, Get F i B → Code A J W z t H c w i B)
    (hl : Limiting P m A c w) (ih : SelectAt P n c w) :
    ∃ G K, Graph G w ∧ Graph K w ∧
      ∀ i B g h, Get F i B → Get G i g → Get K i h → Selected P n B g h c w := by
  apply grouped_choices Z hw ad ih hF (fun i B e => (code i B e).1)
  intro i B he
  obtain ⟨_,s,U,R,hs,hU,hR,hr⟩ := code i B he
  have hi := hF.domain he
  exact hr.category_limiting Z hw ad hc hP hm hq hem (hR.bank Z hJ hA hi)
    ((hW.2 s).mp ⟨i,hs⟩) hU hz ht hH (hR.limiting Z hw hJ hA hi hP.1 hl)

def ChosenSet (a H B g h w : M) : Prop :=
  ∀ x, x ∈ₘ a ↔ x ∈ₘ H ∧ ChosenAt B g h x w

theorem chosenD (a H B g h w : α) :
    D fun e : α → M => ChosenSet (e a) (e H) (e B) (e g) (e h) (e w) := by
  unfold ChosenSet
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply D.ChosenAt

theorem events (Z : ZF M) (hH : PowerOf H n c)
    (hF : Graph F w) (hG : Graph G w) (hK : Graph K w)
    (sel : ∀ i B g h, Get F i B → Get G i g → Get K i h → Selected P n B g h c w) :
    ∃ S, Graph S w ∧ (∀ i a, Get S i a → Large P n a c w) ∧
      ∀ i a B g h, Get S i a → Get F i B → Get G i g → Get K i h → ChosenSet a H B g h w := by
  obtain ⟨S,hS,e⟩ := build Z w (fun e => ∃ B g h, Get (e (par F)) (e fstV) B ∧
    Get (e (par G)) (e fstV) g ∧ Get (e (par K)) (e fstV) h ∧
      ChosenSet (e sndV) (e (par H)) B g h (e (par w)))
    (by apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.Get
        apply D.conj; apply D.Get; apply D.conj; apply D.Get; apply chosenD) (by
      intro i hi
      obtain ⟨B,hB⟩ := hF.2.1 _ hi
      obtain ⟨g,hg⟩ := hG.2.1 _ hi
      obtain ⟨h,hh⟩ := hK.2.1 _ hi
      obtain ⟨a,ha⟩ := Z.cut H (fun e => ChosenAt (e (param B)) (e (param g))
        (e (param h)) (e arg) (e (param w))) (by apply D.ChosenAt)
      change ChosenSet a H B g h w at ha
      refine ⟨a,⟨B,g,h,hB,hg,hh,ha⟩,?_⟩
      rintro a' ⟨C,g',h',hc,hg',hh',ha'⟩
      have eb := hF.2.2 _ _ _ hc hB
      have eg := hG.2.2 _ _ _ hg' hg
      have eh := hK.2.2 _ _ _ hh' hh
      subst C g' h'
      exact Z.ext fun x => (ha' x).trans (ha x).symm)
  change ∀ i a, Get S i a → ∃ B g h, Get F i B ∧ Get G i g ∧ Get K i h ∧ ChosenSet a H B g h w at e
  refine ⟨S,hS,?_,?_⟩
  · intro i a hai
    obtain ⟨B,g,h,hB,hg,hh,ha⟩ := e i a hai
    obtain ⟨_,_,⟨T,hT,h0,hend⟩,hl⟩ := sel i B g h hB hg hh
    exact ⟨T,hT,h0,fun x hx => (hend x hx).trans ((hl x hx).trans
      (Iff.trans ⟨fun he => ⟨(hH x).mpr hx,he⟩,And.right⟩ (ha x).symm))⟩
  · intro i a B g h hai hB hg hh
    obtain ⟨C,g',h',hc,hg',hh',ha⟩ := e i a hai
    have eb := hF.2.2 _ _ _ hc hB
    have eg := hG.2.2 _ _ _ hg' hg
    have eh := hK.2.2 _ _ _ hh' hh
    subst C g' h'
    exact ha

#check family
#check select_family
#check events
#print axioms codeD
#print axioms family
#print axioms select_family
#print axioms chosenD
#print axioms events
end IU.SmallTests.Grouped
