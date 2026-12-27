import GroupIndex1796

/-! Filter a fixed list of small group diagrams by a generic test.
The result is a single graph name. Slots rejected by the test are
filled with an eligible member so every slot has the required class. -/
noncomputable section
namespace IU1796.Groups
open Cardinal Filter EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost
universe u
abbrev Places := Color (2 ^ K.{u})
variable {M : Hull.{u}} {G : Generic M C.{u}}

def branch (b : C.{u}) (x y : W.{u}) : W.{u} :=
  Cohen.mix (fun i : ULift.{u} Bool => if i.down then b else bᶜ)
    (fun i => if i.down then x else y)

theorem sides (b : C.{u}) (x y : W.{u}) :
    b ≤ beq (branch b x y) x ∧ bᶜ ≤ beq (branch b x y) y := by
  have p : Pairwise (fun i j : ULift.{u} Bool =>
      Disjoint (if i.down then b else bᶜ) (if j.down then b else bᶜ)) := by
    rintro ⟨_|_⟩ ⟨_|_⟩ h
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim
  have k := Cohen.mix_eq_on _ (fun i : ULift.{u} Bool => if i.down then x else y) p
  exact ⟨k ⟨true⟩,k ⟨false⟩⟩

def Catalogue {X : Type u} (key : WTests.{u} → X) (H : Places.{u} → WTests.{u}) : Prop :=
  (∀ i, CountableBased (H i)) ∧ ∀ A, CountableBased A →
    ∃ i, key (H i) = key A ∧ Embeds (H i) A

theorem catalogue (h : GCH.{u}) {X : Type u} (key : WTests.{u} → X) (hx : #X ≤ 2 ^ K) :
    ∃ H, Catalogue key H := by
  let S := {z : SectionHost.Table.{u} × X | ∃ A, CountableBased A ∧ key A = z.2 ∧
    ∃ f : Enumeration A, SectionHost.code f = z.1}
  choose R good eq rep using fun i : S => i.property
  obtain ⟨I,H,sz,hg,_⟩ := (ground_and_named h).2.2.1.1.1
  have hI : Nonempty I := Cardinal.mk_ne_zero_iff.mp (sz.trans_ne (lt_of_le_of_lt (bot_le : (0 : Cardinal.{u}) ≤ ℵ₀) (fixedK_uncountable.trans (cantor _))).ne')
  let j := hI.some
  obtain ⟨f⟩ := (hg j).1.1
  have : Nonempty S := ⟨⟨(_,key (H j)),H j,hg j,rfl,f,rfl⟩⟩
  have card : #S ≤ #Places.{u} := by
    refine (mk_subtype_le _).trans ?_
    rw [mk_prod,lift_id,lift_id,mk_ord_toType]
    exact mul_le_of_le (fixedK_uncountable.le.trans (cantor _).le) (table_bound h) hx
  obtain ⟨t⟩ := (Cardinal.le_def _ _).mp card
  refine ⟨R ∘ Function.invFun t,fun i => good _,fun A ha => ?_⟩
  obtain ⟨g⟩ := ha.1.1
  let i : S := ⟨(_,key A),A,ha,rfl,g,rfl⟩
  obtain ⟨r,hr⟩ := rep i
  refine ⟨t i,?_⟩
  rw [Function.comp_apply,Function.leftInverse_invFun t.injective i]
  exact ⟨eq i,SectionHost.transfer (f := g) (g := r) hr.symm⟩

def Selected (G : Generic M C.{u}) (P : WTests.{u} → Prop) (b : WTests.{u} → C.{u}) : Prop :=
  ∀ A, Own M A → (P A ↔ CountableBased A ∧ G.holds (b A))

def Low (G : Generic M C.{u}) (P : WTests.{u} → Prop) : Prop :=
  ∀ j : Places.{u}, Has M j → ∀ L : W.{u}, Own M L →
    ∃ A, Own M A ∧ P A ∧ Interpreted G A ∧
      ∀ i : j.toOrd.val.ToType, Has M i → ∀ D, Own M D → Same G (Raw.read L i) (pack D) →
        ¬ByMap G D A

theorem low_mono {P Q : WTests.{u} → Prop} (h : Low G P) (le : ∀ A, P A → Q A) : Low G Q := by
  intro j hj L hL
  obtain ⟨A,ha,p,r,k⟩ := h j hj L hL
  exact ⟨A,ha,le _ p,r,k⟩

theorem low_of_minimum {P : WTests.{u} → Prop} (h : Minimum G P) : Low G P :=
  fun j hj L hl => (h.2 j hj L hl).1

theorem finish_minimum {P : WTests.{u} → Prop} (hi : ∃ L, Family G P Places.{u} L)
    (lo : Low G P) : Minimum G P := by
  refine ⟨hi,fun j hj L hl => ⟨lo j hj L hl,fun fam => ?_⟩⟩
  obtain ⟨A,ha,p,_,miss⟩ := lo j hj L hl
  obtain ⟨i,hi,D,hd,_,e,z⟩ := (fam.2.2.2 A ha p).2
  exact miss i hi D hd e z

end IU1796.Groups
