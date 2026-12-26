import MixedOrdinary
/-! Cardinal comparisons on the actual interpreted carriers. The size
standard is the interpreted checked ordinal, not its external roster. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {m : Mode r} {a b : PosetRO P}
variable {U D T H E x y z w R : Name (PosetRO P)}


variable {W : Point P}
theorem ListOn.pair_unique (e : ListOn J d U) (k : ListOn J d T)
    (sub : ∀ j, e.live j ≤ k.live j) : OneOne d (e.pack k.val) := by
  intro b _ x y z w p q
  rw [e.read] at p q
  have step (i j : J) (s : B)
      (hi : s ≤ e.live i ⊓ beq x (e.val i) ⊓ beq y (k.val i))
      (hj : s ≤ e.live j ⊓ beq z (e.val j) ⊓ beq w (k.val j)) :
      s ≤ beq x z ↔ s ≤ beq y w := by
    have xi := hi.trans (inf_le_left.trans inf_le_right)
    have zj := hj.trans (inf_le_left.trans inf_le_right)
    have yi := hi.trans inf_le_right
    have wj := hj.trans inf_le_right
    have li := hi.trans (inf_le_left.trans inf_le_left)
    have lj := hj.trans (inf_le_left.trans inf_le_left)
    rcases eq_or_ne i j with rfl|ne
    · exact iff_of_true (chain xi (flipEq zj)) (chain yi (flipEq wj))
    · exact ⟨fun h => ((le_inf (le_inf li lj) (chain (flipEq xi) (chain h zj))).trans
        (e.sep i j ne)).trans bot_le,
        fun h => ((le_inf (le_inf (li.trans (sub i)) (lj.trans (sub j)))
          (chain (flipEq yi) (chain h wj))).trans (k.sep i j ne)).trans bot_le⟩
  constructor
  · intro h
    exact casesOnJoin p fun i t ht hi => casesOnJoin (ht.trans q) fun j s hs hj =>
      (step i j s (hs.trans hi) hj).mp (hs.trans (ht.trans h))
  · intro h
    exact casesOnJoin p fun i t ht hi => casesOnJoin (ht.trans q) fun j s hs hj =>
      (step i j s (hs.trans hi) hj).mpr (hs.trans (ht.trans h))

namespace Model
variable (A : Model W)

theorem compare (hd : W.sees d) (e : ListOn J d U) (k : ListOn J d T)
    (sub : ∀ j, e.live j ≤ k.live j) :
    ∃ f : A.carrier (A.eval U) → A.carrier (A.eval T),
      Function.Injective f ∧ ∀ x, A.link (A.eval (e.pack k.val)) x.val (f x).val := by
  have step (x : A.carrier (A.eval U)) :
      ∃ y : A.carrier (A.eval T), A.link (A.eval (e.pack k.val)) x.val y.val := by
    rcases x with ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := A.onto x
    have here := W.meet hd ((A.member _ _).mp hx)
    have h : d ⊓ mem x U ≤ ⨆ y, mem y T ⊓ mem (pair x y) (e.pack k.val) := by
      rw [e.exactMem]
      refine iSup_le fun i => le_iSup_of_le (k.val i)
        (le_inf (inf_le_left.trans ((sub i).trans (k.member i))) ?_)
      rw [e.read]
      exact le_iSup_of_le i (le_inf le_rfl (same _ _))
    obtain ⟨y,hy,he⟩ := selectImage _ _ _ h
    exact ⟨⟨A.eval y,(A.member _ _).mpr (W.up hy here)⟩,A.link_eval.mpr (W.up he here)⟩
  choose f hf using step
  exact ⟨f,fun i j h => Subtype.ext ((A.readsMap hd (e.pair_unique k sub) _ _ _ _
    (hf i) (hf j)).mpr (congrArg Subtype.val h)),hf⟩

theorem index_size {F : Family r J d} (hd : W.sees d) (lab : J → PSet.{u})
    (hl : ∀ i j, PSet.Equiv (lab i) (lab j) → i = j) :
    #(A.carrier (A.eval F.domain)) ≤ #(A.carrier (A.eval (check (ProofRoster J lab)))) ∧
    ((∀ j, d ≤ F.idx.live j) →
      #(A.carrier (A.eval F.domain)) = #(A.carrier (A.eval (check (ProofRoster J lab))))) := by
  let k := checkedList lab hl d
  obtain ⟨_,inj,_⟩ := A.compare hd F.idx k F.idx.bound
  refine ⟨mk_le_of_injective inj,fun live => le_antisymm (mk_le_of_injective inj) ?_⟩
  obtain ⟨_,rev,_⟩ := A.compare hd k F.idx live
  exact mk_le_of_injective rev

theorem vertex_size (G : Graph P r) (h : W.sees G.zone) :
    #(A.carrier (A.eval G.vertices)) ≤ #(A.carrier (A.eval (check (ProofRoster V L)))) := by
  obtain ⟨_,inj,_⟩ := A.compare h G.pts (checkedList L (ordLabel_inj _) G.zone) G.pts.bound
  exact mk_le_of_injective inj

theorem degrees {U D T H E : A.Obj} (h : A.Copy m U D T H E) (val : m.val) :
    ∃ f : A.carrier U → A.carrier T, Function.Injective f ∧
      (∀ x, A.link E x.val (f x).val) ∧
      ∀ x, #(A.neighbors U D x.val) = #(A.neighbors T H (f x).val) := by
  obtain ⟨_,f,hf,he,sign,rev,_⟩ := h
  refine ⟨f,hf,he,?_⟩
  intro x
  obtain ⟨_,_,rg,_⟩ := rev val x
  refine le_antisymm ?_ (mk_le_of_injective rg)
  let g (z : A.neighbors U D x.val) : A.neighbors T H (f x).val :=
    ⟨(f ⟨z.val,z.property.1⟩).val,(f _).property,(sign x _).mp z.property.2⟩
  refine mk_le_of_injective (f := g) fun i j ij => ?_
  have eq : f ⟨i.val,i.property.1⟩ = f ⟨j.val,j.property.1⟩ :=
    Subtype.ext (congrArg (fun z : A.neighbors T H (f x).val => z.val) ij)
  exact Subtype.ext (congrArg (fun z : A.carrier U => z.val) (hf eq))
end Model
end MixedBV.Internal
end
