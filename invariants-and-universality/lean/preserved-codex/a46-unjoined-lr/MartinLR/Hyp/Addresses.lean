import MartinLR.Hyp.Relative
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {I₀ K₀ : Real M}

def package (i n : N M) :=
  if side i = 0 then ev (cp (rank i) n) else S (ev (cp (rank i) n))

theorem pack_even (i n : N M) : package (ev i) n = ev (cp i n) := by
  simp [package,side,rank,div_even]

theorem pack_odd (i n : N M) : package (S (ev i)) n = S (ev (cp i n)) := by
  simp [package,side,rank,div_odd,nz]

theorem package_onto (w : N M) : ∃ i n, package i n = w := by
  rcases parity w with ⟨w,rfl|rfl⟩
  · exact ⟨ev (lo w),hi w,by rw [pack_even,RR.Internal.Listing.Lottery.Shift.full_pair]⟩
  exact ⟨S (ev (lo w)),hi w,by rw [pack_odd,RR.Internal.Listing.Lottery.Shift.full_pair]⟩

theorem packagePC (s : Fn M) : Computes s (fun k => package (lo k) (hi k)) :=
  let h := (compDiv s).ap Computes.ident.left
  let v := h.left.pair Computes.ident.right
  h.right.ifz (v.add v) (v.add v).succ

theorem oe (I K : Real M) (i j : N M) : ¬Lt (sumOrd I K) (S (ev i)) (ev j) := by
  rw [sum_order]
  simp only [side,div_even,div_odd,hi_cp,lt0,nz,false_and,or_self,not_false_eq_true]

/-- Explicit identification of the interleaved bit order with row-then-bit
comparison on the ordinal sum. -/
theorem package_order (I K : Real M) (i j n m : N M) :
    Lt (sumOrd (bits I) (bits K)) (package i n) (package j m) ↔
      Lt (sumOrd I K) i j ∨ i = j ∧ n < m := by
  rcases parity i with ⟨i,rfl|rfl⟩ <;> rcases parity j with ⟨j,rfl|rfl⟩
  · have eq : ev i = ev j ↔ i = j := by
      refine ⟨fun h => ?_,fun h => by rw [h]⟩
      have u := congrArg div2 h
      rw [div_even,div_even] at u
      exact (cp_inj u).1
    rw [pack_even,pack_even,ee,bit_order,ee,eq,lo_cp,lo_cp,hi_cp,hi_cp]
  · rw [pack_even,pack_odd]
    exact iff_of_true (eo _ _ _ _) (.inl (eo _ _ _ _))
  · rw [pack_odd,pack_even]
    apply iff_of_false (oe _ _ _ _)
    rintro (h|⟨h,_⟩)
    · exact oe _ _ _ _ h
    have u := congrArg div2 h
    rw [div_odd,div_even] at u
    exact nz (cp_inj u).2
  have eq : S (ev i) = S (ev j) ↔ i = j := by
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    have u := congrArg div2 h
    rw [div_odd,div_odd] at u
    exact (cp_inj u).1
  rw [pack_odd,pack_odd,oo,bit_order,oo,eq,lo_cp,lo_cp,hi_cp,hi_cp]

def onePlus (K : Real M) :=
  relation (ProductLt IU823FO.bool pred (natural M) (part (natural M) K))

theorem plusD (K : Real M) : RelD M (ProductLt IU823FO.bool pred (natural M) (part (natural M) K)) := by
  intro Γ A I J i j
  apply D.or (ltD (RV.const _) i.bool j.bool)
  apply D.and (i.bool.eq j.bool)
  let q := i.bool.eq (Num.const 0)
  apply ((q.imp (ltD (RV.const (natural M)) i.pred j.pred)).and
    (q.neg.imp (ltD (RV.const K) i.pred j.pred))).congr
  intro z
  by_cases e : IU823FO.bool (I z) = 0 <;> simp [part,e]

theorem first_full (h : Full K₀) : Full (onePlus K₀) := by
  apply product_full (Computes.ident (o:=bit K₀)).bool.1 (Computes.ident (o:=bit K₀)).prev.1 _
    b0 pred0 (natFull M) (fun _ => by unfold part;split;exact natFull _;exact h) (plusD _)
  intro i j a b
  rcases casesN i with rfl|⟨i,rfl⟩ <;> rcases casesN j with rfl|⟨j,rfl⟩
  · rfl
  · simp only [IU823FO.bool,ite_true,sn,ite_false] at a
    exact (nz a.symm).elim
  · simp only [IU823FO.bool,ite_true,sn,ite_false] at a
    exact (nz a).elim
  rw [pred_s,pred_s] at b
  rw [b]

theorem suffix_order (K : Real M) (i j : N M) :
    Lt (onePlus K) (S i) (S j) ↔ Lt K i j := by
  rw [onePlus,rel_lt (P:=ProductLt IU823FO.bool pred (natural M) (part (natural M) K))
    (plusD K),ProductLt,natLt]
  simp [IU823FO.bool,part,sn,nz,ir]

theorem first_hierarchy (h : Full K₀) (u : TLe K₀ x) :
    TLe (hierarchy K₀ x) (hierarchy (onePlus K₀) x) := by
  have f := first_full h
  let R := fun (w i : N M) => S i = w
  apply transport (R:=R) (δ:=fun k => S (hi k)) (ρ:=S) h.1 f.1 (TLe.refl _) u
    (fun i j => j.s.eq i) Computes.ident.right.succ Computes.ident.succ
    (fun w i _ => ⟨f.2.1 w,h.2.1 i⟩) _ (fun _ _ => rfl) _ (fun _ _ _ => rfl)
  intro w i j q t
  change S i = w at q
  rw [hi_cp,← q]
  exact ⟨(suffix_order _ _ _).mpr t,rfl⟩

def firstAddress (i n : N M) :=
  if i = 0 then ev n else S (ev (cp (pred i) n))

theorem first_addressPC (s : Fn M) : Computes s (fun k => firstAddress (lo k) (hi k)) :=
  let a := Computes.ident (o:=s)
  let b := a.left.prev.pair a.right
  a.left.ifz (a.right.add a.right) (b.add b).succ

theorem first_address_onto (w : N M) : ∃ i n, firstAddress i n = w := by
  rcases parity w with ⟨w,rfl|rfl⟩
  · exact ⟨0,w,ite_eq_left rfl⟩
  exact ⟨S (lo w),hi w,by rw [firstAddress,ite_eq_right (sn _),pred_s,
    RR.Internal.Listing.Lottery.Shift.full_pair]⟩

theorem first_address_order (h : Full K₀) (i j n m : N M) :
    Lt (sumOrd (natural M) (bits K₀)) (firstAddress i n) (firstAddress j m) ↔
      Lt (onePlus K₀) i j ∨ i = j ∧ n < m := by
  have q := first_full h
  rcases casesN i with rfl|⟨i,rfl⟩ <;> rcases casesN j with rfl|⟨j,rfl⟩
  · simp [firstAddress,ee,natLt,q.2.2]
  · simp only [firstAddress,ite_true,sn,ite_false]
    exact iff_of_true (eo _ _ _ _)
      (.inl ((q.1.1.2.2.2 _ _ (q.2.1 0) (q.2.1 _) (Ne.symm (sn _))).resolve_right (q.2.2 _)))
  · simp [firstAddress,oe,sn,q.2.2]
  have e : S i = S j ↔ i = j := ⟨injS,congrArg S⟩
  simp only [firstAddress,sn,ite_false,pred_s,oo,bit_order,lo_cp,hi_cp,suffix_order,e]

end MartinLR.Hyp
