import MartinLR.Hyp.Addresses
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

open Computes RR.Internal
variable {o a K₀ : Real M} {p q : Fn M}

private theorem either {P Q : N M → Prop} (u : Check s P) (v : Check s Q) :
    Check s (fun n => P n ∨ Q n) := by
  apply (IU8114.Finite.impliesPC u.neg v).congr
  intro n
  by_cases t : P n <;> simp [t]

theorem relation_le {P : N M → N M → Prop} (d : RelD M P)
    (h : Check (bit x) (fun k => P (lo k) (hi k))) : TLe (relation P) x := by
  apply read_tape
  apply (either (Check.eq ident.left (kon 0)) (h.pre (ident.left.prev.pair ident.right))).congr
  intro i
  rw [relation,pack_iff (rel_test (P:=P) d),lo_cp,hi_cp]

theorem natural_le (x : Real M) : TLe (natural M) x :=
  relation_le (P:=(· < ·)) (fun i j => i.lt j) (Check.lt ident.left ident.right)

theorem check_lt (l : TLe o x) (g : Computes (bit x) p) (h : Computes (bit x) q) :
    Check (bit x) (fun k => Lt o (p k) (q k)) :=
  Check.eq (Computes.ap l (g.succ.pair h)) (kon _)

theorem bits_le (l : TLe o x) : TLe (bits o) x :=
  relation_le (P:=ProductLt lo hi o (fun _ => natural M)) (bitsD o)
    (either (check_lt l ident.left.left ident.right.left)
      ((Check.eq ident.left.left ident.right.left).both
        (check_lt (natural_le _) ident.left.right ident.right.right)))

theorem product_le {c : Real M} (l : TLe a x) (v : TLe c x)
    (u : Computes (bit x) p) (w : Computes (bit x) q)
    (d : RelD M (ProductLt p q (natural M) (part a c))) :
    TLe (relation (ProductLt p q (natural M) (part a c))) x := by
  apply relation_le (P:=ProductLt p q (natural M) (part a c)) d
  apply either (check_lt (natural_le _) (u.ap ident.left) (u.ap ident.right))
  apply (Check.eq (u.ap ident.left) (u.ap ident.right)).both
  apply (IU8114.Finite.selectPC (Check.eq (u.ap ident.left) (kon 0))
    (check_lt l (w.ap ident.left) (w.ap ident.right))
    (check_lt v (w.ap ident.left) (w.ap ident.right))).congr
  intro k
  by_cases e : p (lo k) = 0 <;> simp [part,e]

theorem sum_le (l : TLe a x) (v : TLe o x) : TLe (sumOrd a o) x :=
  product_le (p:=side) (q:=rank) l v (compDiv _).right (compDiv _).left (sumD a o)

theorem onePlus_le (l : TLe o x) : TLe (onePlus o) x :=
  product_le (p:=IU823FO.bool) (q:=pred) (natural_le x) l ident.bool ident.prev (plusD o)

theorem Upper.append (v : Upper K₀ x b) (h : Full K₀) (g : Full o) (l : TLe o x) :
    Upper (sumOrd o K₀) x b :=
  let r := sum_right g h v.1
  ⟨sum_le l v.1,v.2.1.trans r,v.2.2.trans r⟩

theorem Upper.prepend (v : Upper K₀ x b) (h : Full K₀) : Upper (onePlus K₀) x b :=
  let r := first_hierarchy h v.1
  ⟨onePlus_le v.1,v.2.1.trans r,v.2.2.trans r⟩

/-- Simultaneous extension of the old mark and the computation of the
upper witness. The array ordering is identified by package_order. -/
theorem extend_order (h : Full K₀) (v : Upper K₀ x b) (g : Full o) (l : TLe o x)
    (r : Marks.RandomMark x (bits o) a) :
    Full (sumOrd o K₀) ∧ Upper (sumOrd o K₀) x b ∧
    ∃ y, Marks.RandomMark x (sumOrd (bits o) (bits K₀)) (join a y) ∧
      ∀ i, bit (join a y) (ev i) = bit a i := by
  obtain ⟨y,t⟩ := Marks.append_mark h r
  exact ⟨sum_full g h,v.append h g l,y,t,fun i => (join_spec _ _ i).1⟩

/-- Specialize to one old row, with the exact fixed first minimum. -/
theorem extend_first (h : Full K₀) (v : Upper K₀ x b)
    (r : Marks.Minimum (natural M) (fun z => ¬OpenAt (Joint.test x) 0 z) a) :
    Full (onePlus K₀) ∧ Upper (onePlus K₀) x b ∧
    ∃ y, Marks.RandomMark x (sumOrd (natural M) (bits K₀)) (join a y) ∧
      ∀ n, bit (join a y) (firstAddress 0 n) = bit a n := by
  have m : Marks.RandomMark x (natural M) a :=
    ⟨(Joint.test_exact _ _).mpr (fun p => r.1 (p 0)),_,Marks.universal_effective _ _,r⟩
  obtain ⟨y,t⟩ := Marks.append_mark h m
  exact ⟨first_full h,v.prepend h,y,t,fun n => by
    rw [firstAddress,ite_eq_left rfl]; exact (join_spec _ _ n).1⟩

/-- The same single full order works for the entire cone of LR witnesses
and for every first-row minimum on that cone. -/
theorem fixed_first (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    (c : Cof (fun x => ∃ A B, F x = degree A ∧ HYP x B ∧
      ∀ z, MartinLof B z → MartinLof A z)) :
    ∃ K : Real M, Full K ∧ Full (onePlus K) ∧ OnCone (fun x =>
      ∃ A B, F x = degree A ∧ Upper (onePlus K) x B ∧
       (∀ z, MartinLof B z → MartinLof A z) ∧
       ∀ m, Marks.Minimum (natural M) (fun z => ¬OpenAt (Joint.test x) 0 z) m →
        ∃ y, Marks.RandomMark x (sumOrd (natural M) (bits K)) (join m y) ∧
          ∀ n, bit (join m y) (firstAddress 0 n) = bit m n) := by
  obtain ⟨K,h,v,t⟩ := fixed_lr ad f c
  refine ⟨K,h,first_full h,v,fun x l => ?_⟩
  obtain ⟨A,B,e,p,w⟩ := t x l
  exact ⟨A,B,e,p.prepend h,w,fun _ r => (extend_first h p r).2.2⟩

end MartinLR.Hyp
