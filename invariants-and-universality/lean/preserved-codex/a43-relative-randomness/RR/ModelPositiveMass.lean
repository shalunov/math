import RR.ModelLawRecord

/-! The strict coordinate tests suffice to enumerate overlapping mass
boxes. Equality with a dyadic threshold need never be decided. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Chart
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x : Γ → Real M}
variable {b U : Real M} {f g a c : Fn M} {u p n l v k : N M}

def row (i : N M) := cp (S (ev i)) (cp 0 (cp 0 (cp 0 0)))

theorem rowPC (h : Computes (Null M) f) :
    Computes (Null M) (fun i => row (f i)) := (h.add h).succ.pair (kon _)

theorem lower_sound (h : BoundAt (law b U) (row k) 1 u p) :
    ∃ d, Reaches U k p u d := by
  obtain ⟨m,t⟩ := (lower_at (rows_brackets b U) _ _ _).mp h
  simp only [credit,debt,sign,exponent,row,rows,lo_cp,hi_cp,div_odd,ite_eq_right nz,
    ite_true,zero_stretch,stretch_zero,zp,p0] at t
  obtain ⟨d,z⟩ := (edge_spec U k m).1
  refine ⟨d,?_⟩
  apply cancel_stretch (n:=m)
  rw [stretch_swap u,stretch_swap (charge _ _ _)]
  apply ll (stretch_mono _ (.inr t))
  rw [stretch_swap]
  exact stretch_mono _ z

theorem upper_sound (h : BoundAt (law b U) (row k) 0 u p) (d : N M) :
    stretch (charge U k d) p ≤ stretch u d := by
  obtain ⟨m,t⟩ := (upper_at (rows_brackets b U) _ _ _).mp h
  simp only [top,baseCost,sign,exponent,row,rows,lo_cp,hi_cp,div_odd,ite_eq_right nz,
    ite_true,zero_stretch,stretch_zero,zp,p0] at t
  have z : stretch (charge U k d) m ≤ stretch (S (edge U k m)) d :=
    (total _ _).resolve_right (fun e => (edge_spec U k m).2 ⟨d,.inr e⟩)
  apply cancel_stretch (n:=m)
  rw [stretch_swap (charge _ _ _),stretch_swap u]
  apply ll (stretch_mono _ z)
  rw [stretch_swap]
  exact stretch_mono _ (.inr t)

def SomeLower (B : Real M) (l j p x : N M) :=
  x = 0 ∨ ∃ e, e < l ∧ BoundAt B (row (cp j e)) 1 x p

def AllUpper (B : Real M) (l j p x : N M) :=
  ∀ e, e < l → BoundAt B (row (cp j e)) 0 (plus x (S 1)) p

def upperWord (l j p x : N M) :=
  tab l (fun e => compareAt (row (cp j e)) 0 (plus x (S 1)) p)

theorem upperPC (l : N M) (a : Computes (Null M) f) (h : Computes (Null M) g)
    (z : Computes (Null M) c) : Computes (Null M) (fun i => upperWord l (f i) (g i) (c i)) :=
  Computes.tab (r:=fun i e => compareAt (row (cp (f i) e)) 0 (plus (c i) (S 1)) (g i))
    (kon _) (comparePC (rowPC ((a.ap ident.left).pair ident.right)) (kon 0)
      ((z.ap ident.left).add (kon _)) (h.ap ident.left))

theorem upperWord_spec (B : Real M) (l j p x : N M) :
    Shows (upperWord l j p x) B ↔ AllUpper B l j p x := by
  have g := (comparePC (M:=M) (rowPC ((kon j).pair ident)) (kon 0) (kon (plus x (S 1)))
    (kon p)).1
  unfold Shows upperWord AllUpper
  rw [lo_tab]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro t
  rw [look_tab g t]
  rfl

def boxes (l v : N M) : Op M where
  live z := hi (lo z) = 0 ∨ hi z < l
  need z :=
    let x := hi (lo z)
    let p := plus v (ev (lo (lo (lo z))))
    let j := hi (lo (lo z))
    let w := upperWord l j p x
    if x = 0 then w else extra w (compareAt (row (cp j (hi z))) 1 x p)
  test := ((Check.eq ident.left.right (kon 0)).neg.both (Check.lt ident.right (kon l)).neg).neg.congr
    (fun _ => by simp only [not_and,not_not]; exact Classical.or_iff_not_imp_left.symm)
  asks := by
    have x := ident (o:=Null M) |>.left.right
    have j := ident (o:=Null M) |>.left.left.right
    have n := ident (o:=Null M) |>.left.left.left
    have p := (kon v).add (n.add n)
    have w := upperPC l j p x
    exact x.ifz w (extraPC w (comparePC (rowPC (j.pair ident.right)) (kon 1) x p))

theorem boxes_spec (B : Real M) (l v n j x : N M) :
    Box (Listing.run (boxes l v) B) n j x ↔
      SomeLower B l j (plus v (ev n)) x ∧ AllUpper B l j (plus v (ev n)) x := by
  rw [Box,listed]
  simp only [Hits,Fires,boxes,lo_cp,hi_cp]
  by_cases a : x = 0
  · simp only [a,ite_true,true_or,true_and,upperWord_spec,SomeLower]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩
  simp only [ite_false,extra_spec,upperWord_spec,SomeLower,a,false_or,BoundAt]
  exact ⟨fun ⟨e,h,u,t⟩ => ⟨⟨e,h,t⟩,u⟩,fun ⟨⟨e,h,t⟩,u⟩ => ⟨e,h,u,t⟩⟩

theorem boxes_sub (b U : Real M) (l v n j x : N M)
    (g : Box (Listing.run (boxes l v) (law b U)) n j x) :
    Box (massCode l v U) n j x := by
  obtain ⟨a,c⟩ := (boxes_spec _ _ _ _ _ _).mp g
  apply (mass_spec _ _ _ _ _ _).mpr
  refine ⟨?_,fun e h => upper_sound (c e h)⟩
  rcases a with y|⟨e,h,t⟩
  · exact .inl y
  exact .inr ⟨e,h,lower_sound t⟩

theorem boxes_complete (b U : Real M) (l v : N M) :
    Complete (Listing.run (boxes l v) (law b U)) := by
  intro n j
  let p := plus v (ev n)
  let P := SomeLower (law b U) l j p
  have d : LocalPred M P := by
    intro Γ A i a
    apply D.or (a.eq (Num.const _))
    apply D.exN
    let e := Num.norm (V.last A)
    have r := (FnV.fixed (comparePC (M:=M) (rowPC ((kon j).pair ident.left)) (kon 1)
      ident.right (kon p)).1).call (e.cp a.up)
    apply D.and (e.lt (Num.const _))
    simpa only [lo_cp,hi_cp,BoundAt] using (bitD (RV.const (law b U)) r).eq (Num.const 1)
  have w : Bounded P := by
    refine ⟨S (pow p),?_⟩
    rintro x (rfl|⟨_,_,h⟩)
    · exact ltS.mpr (zle _)
    obtain ⟨_,r⟩ := lower_sound h
    exact ltS.mpr (reaches_le r)
  obtain ⟨x,r,t⟩ := max_index d (.inl rfl) w
  refine ⟨x,(boxes_spec _ _ _ _ _ _).mpr ⟨r,fun e h => ?_⟩⟩
  have g : S x < plus x (S 1) := by rw [show (1:N M) = S 0 from rfl,ps,ps,p0]; exact next _
  exact ((coordinates (rows_brackets b U)).locate (row (cp j e)) _ _ p g).resolve_left
    (fun s => t (.inr ⟨e,h,s⟩))

/-- Compose a batch of positive mass queries into a single radius rule. -/
def radiusProgram (l v : N M) : Op M where
  live z :=
    let t := cp (lo z) (lo (hi z))
    (Radius.operator M).live t ∧
      Batch (boxes l v) ((Radius.operator M).need t) (lo (hi (hi z))) (hi (hi (hi z)))
  need z := hi (hi (hi z))
  test := by
    have t := ident (o:=Null M) |>.left.pair ident.right.left
    exact ((Radius.operator M).test.pre t).both (batchPC (boxes l v)
      ((Radius.operator M).asks.ap t) ident.right.right.left ident.right.right.right)
  asks := ident.right.right.right

theorem radius_run (l v : N M) (X : Real M) :
    Listing.run (radiusProgram l v) X =
      Listing.run (Radius.operator M) (Listing.run (boxes l v) X) := by
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed,listed]
  simp only [Hits,Fires,radiusProgram,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,⟨h,a⟩,w⟩
    exact ⟨lo t,h,(batch_iff _ _ _).mpr ⟨_,_,a,w⟩⟩
  rintro ⟨d,h,a⟩
  obtain ⟨t,w,z,y⟩ := (batch_iff _ _ _).mp a
  exact ⟨cp d (cp t w),by simp only [lo_cp,hi_cp]; exact ⟨⟨h,z⟩,y⟩⟩

theorem law_radius (h : Vanishes U l) (v : N M) (b : Real M) :
    let I := Listing.run (boxes l v) (law b U)
    let out := Listing.run (radiusProgram l v) (law b U)
    (∀ t u p, bit out (cp v (cp t (cp u p))) = 1 ↔ CutAt I v t u p) ∧
    CutAt I v 0 0 0 ∧ (∀ u p, CutAt I v 0 u p → ¬CutAt I v 1 u p) ∧
    (∀ x y p, x < y → CutAt I v 0 x p ∨ CutAt I v 1 y p) ∧
    ∃ j, (¬CutAt I v 0 1 j) ∧ ∃ a k, a < pow k ∧ Ceiling U l j (plus v k) a := by
  let I := Listing.run (boxes l v) (law b U)
  have s := boxes_sub b U l v
  have d := boxes_complete b U l v
  have c : Coherent I := fun n m i x y u t =>
    mass_coherent l v U n m i x y (s _ _ _ u) (s _ _ _ t)
  obtain ⟨z,a,g,j,⟨n,x,_,w,y⟩,t⟩ := radius_spec d c (gap_of_boxes h v d s) v
  refine ⟨?_,z,a,g,j,t,_,_,y,((mass_spec _ _ _ _ _ _).mp (s _ _ _ w)).2⟩
  intro t u p
  rw [radius_run,Radius.cuts]

end RR.Internal.Chart
