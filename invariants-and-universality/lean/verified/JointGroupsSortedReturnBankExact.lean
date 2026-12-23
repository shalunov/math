module
public import JointGroupsSortedReturnGuestExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Decode
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
variable (f : P.Sym) (i j : Fin (P.arity f))

def returnParameterSorts : Finset P.sorts :=
  (Finset.univ.image (P.input f)) ∪
    (routeDummySorts (P.output f) (sortHeight (P.output f) (P.input f i)) (P.input f i) ∪
     routeDummySorts (P.output f) (sortHeight (P.output f) (P.input f j)) (P.input f j))

variable (H : SortedSetCode P b)

abbrev ReturnParameterGuess := ∀ s : returnParameterSorts f i j, H.carrier s.val

def returnDefault (s : P.sorts) : H.carrier s := ⟨(H.nonempty s).choose,(H.nonempty s).choose_spec⟩

def returnParameterRead (v : ReturnParameterGuess f i j H) (s : P.sorts) : H.carrier s :=
  if h : s ∈ returnParameterSorts f i j then v ⟨s,h⟩ else returnDefault H s

def evaluatedReturn (d : ∀ s, H.carrier s) (s : P.sorts) (x : H.carrier (P.output f)) : H.carrier s :=
  evaluateSortRoute H.operate d (P.output f) x (sortHeight (P.output f) s) s

def returnTerm (d : ∀ s, H.carrier s) (x y : H.carrier (P.output f)) : H.carrier (P.output f) :=
  H.operate f (returnArguments d f i j (evaluatedReturn f H d (P.input f i) x)
    (evaluatedReturn f H d (P.input f j) y))

theorem returnTerm_uses (d d' : ∀ s, H.carrier s)
    (h : ∀ s ∈ returnParameterSorts f i j, d s = d' s) (x y : H.carrier (P.output f)) :
    returnTerm f i j H d x y = returnTerm f i j H d' x y := by
  have hL : evaluatedReturn f H d (P.input f i) x = evaluatedReturn f H d' (P.input f i) x :=
    by
      unfold evaluatedReturn
      exact evaluateSortRoute_uses H.operate d d' (P.output f) x _ _ (fun s hs =>
        h s (Finset.mem_union_right _ (Finset.mem_union_left _ hs)))
  have hR : evaluatedReturn f H d (P.input f j) y = evaluatedReturn f H d' (P.input f j) y :=
    by
      unfold evaluatedReturn
      exact evaluateSortRoute_uses H.operate d d' (P.output f) y _ _ (fun s hs =>
        h s (Finset.mem_union_right _ (Finset.mem_union_right _ hs)))
  unfold returnTerm
  rw [hL,hR]
  congr 1
  funext k
  by_cases hik : i = k
  · simp only [returnArguments,dite_eq_left hik]
  · by_cases hjk : j = k
    · simp only [returnArguments,dite_eq_right hik,dite_eq_left hjk]
    · simp only [returnArguments,dite_eq_right hik,dite_eq_right hjk]
      exact h (P.input f k) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem returnTerm_recovers (B : BinarySetCode a) (hne : i ≠ j)
    (hi : SortedReach P (P.output f) (P.input f i)) (hj : SortedReach P (P.output f) (P.input f j))
    (e : ∀ t, Option B.carrier ↪ H.carrier t)
    (he : ∀ g v, H.operate g (fun k => e (P.input g k) (v k)) =
      e (P.output g) (returnGuestRawOp B f i j g v)) (x y : B.carrier) :
    returnTerm f i j H (fun t => e t none) (e (P.output f) (some x)) (e (P.output f) (some y)) =
      e (P.output f) (some (B.mul x y)) := by
  have hOne (s : P.sorts) (hr : SortedReach P (P.output f) s) (z : B.carrier) :
      evaluatedReturn f H (fun t => e t none) s (e (P.output f) (some z)) = e s (some z) := by
    unfold evaluatedReturn
    rw [evaluateSortRoute_maps (returnGuestRawOp B f i j) (fun _ => none) (P.output f) (some z)
      H.operate (fun t w => e t w) he]
    rw [returnGuestRoute_some B f i j _ s hr le_rfl]
  unfold returnTerm
  rw [hOne _ hi,hOne _ hj,returnArguments_map (X:=fun _ => Option B.carrier)
    (fun _ => none) (fun t z => e t z),he,returnGuestRawOp_at,
    returnArguments_i,returnArguments_j _ _ _ _ hne]
  rfl

theorem returnGuesses_card (hb : ℵ₀ ≤ b) : Cardinal.mk (ReturnParameterGuess f i j H) ≤ b := by
  let e (x : ReturnParameterGuess f i j H) : (returnParameterSorts f i j) → Slot b := fun s => (x s).val
  have he : Function.Injective e := fun _ _ h => funext (fun s => Subtype.ext (congrFun h s))
  apply (Cardinal.mk_le_of_injective he).trans
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType,Cardinal.mk_fintype,Cardinal.power_natCast]
  exact Cardinal.power_nat_le hb

abbrev ReturnBankCarrier := ReturnParameterGuess f i j H × H.carrier (P.output f)

def returnBankProduct (x y : ReturnBankCarrier f i j H) : ReturnBankCarrier f i j H :=
  if x.1 = y.1 then (x.1,returnTerm f i j H (returnParameterRead f i j H x.1) x.2 y.2) else x

theorem returnBank_bound (hb : ℵ₀ ≤ b) : Cardinal.mk (ReturnBankCarrier f i j H) ≤ b :=
  slot_card_pair hb (returnGuesses_card f i j H hb)
    ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b))

def returnBinaryBank (hb : ℵ₀ ≤ b) : BinarySetCode b :=
  normalizedBinarySet (returnBank_bound f i j H hb) (fun s => returnDefault H s.val,returnDefault H (P.output f))
    (returnBankProduct f i j H)

theorem returnBank_receives (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (B : BinarySetCode a)
    (hne : i ≠ j) (hi : SortedReach P (P.output f) (P.input f i)) (hj : SortedReach P (P.output f) (P.input f j))
    (h : SortedSetReceives (returnSortedGuest B f i j ha) H) :
    BinarySetReceives B (returnBinaryBank f i j H hb) := by
  obtain ⟨e,he⟩ := returnSortedGuest_reads B f i j ha H h
  let v : ReturnParameterGuess f i j H := fun s => e s.val none
  let embed : B.carrier ↪ ReturnBankCarrier f i j H :=
    ⟨fun x => (v,e (P.output f) (some x)),fun _ _ hxy =>
      Option.some.inj ((e (P.output f)).injective (congrArg Prod.snd hxy))⟩
  let N := normalizedSortIso (returnBank_bound f i j H hb)
  refine ⟨embed.trans N.toEmbedding,fun x y => ?_⟩
  change N (returnBankProduct f i j H (N.symm (N (embed x))) (N.symm (N (embed y)))) =
    N (embed (B.mul x y))
  simp only [Equiv.symm_apply_apply]
  apply congrArg N
  change (if v = v then (v,returnTerm f i j H (returnParameterRead f i j H v)
    (e (P.output f) (some x)) (e (P.output f) (some y))) else _) = _
  rw [ite_eq_left rfl]
  change (v,_) = (v,e (P.output f) (some (B.mul x y)))
  refine Prod.ext rfl ?_
  have hv : ∀ s ∈ returnParameterSorts f i j, returnParameterRead f i j H v s = e s none :=
    fun s hS => by simp only [returnParameterRead,dite_eq_left hS,v]
  rw [returnTerm_uses f i j H _ _ hv,returnTerm_recovers f i j H B hne hi hj e he]
end Decode

theorem binary_cover_of_sorted_return {P : SortedOperationSignature.{u}}
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (q : Cardinal.{u}) (hret : SortedReturns P) :
    SortedSetCover P a b q → BinarySetCover a b q := by
  obtain ⟨f,i,j,hne,hi,hj⟩ := hret
  exact cofinalAt_of_coding (fun B => returnSortedGuest B f i j ha)
    (fun H => returnBinaryBank f i j H (ha.trans hab))
    (fun B H h => returnBank_receives f i j H ha (ha.trans hab) B hne hi hj h) q

#print axioms returnBank_receives
#print axioms binary_cover_of_sorted_return
end
end IU.Root.Ch17.JointGroups
