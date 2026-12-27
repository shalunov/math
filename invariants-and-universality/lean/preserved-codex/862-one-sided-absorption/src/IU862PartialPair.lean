import IU862PartialSD
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge.Partial
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500
open IU822Internal.Oracle
open IU822Internal

variable {o f g : Fn M} {P : N M → Prop}

theorem SD.pre (p : SD o P) (h : Computes o f) : SD o (fun i => P (f i)) := by
  obtain ⟨t,d,e⟩ := p
  refine ⟨_,d.ap ((h.ap Computes.ident.left).pair Computes.ident.right),fun i => ?_⟩
  simpa only [lo_cp,hi_cp] using e (f i)

def Tracks (o : Fn M) (u : M.obj) := SD o (fun z => app u (lo z).v (hi z).v)

theorem Tracks.ap {u : M.obj} (a : Tracks o u) (h : Computes o f) (k : Computes o g) :
    SD o (fun i => app u (f i).v (g i).v) :=
  (SD.pre a (h.pair k)).congr fun _ => by simp only [lo_cp,hi_cp]

theorem track_graph {z : M.obj} (d : Computes o f) (g : Graph f z) : Tracks o z :=
  (SD.eq Computes.ident.right (d.ap Computes.ident.left)).congr fun _ =>
    (show (_ = _) ↔ app z _ _ from by rw [graph_app g]; exact ⟨congrArg N.v,N.ext⟩)

theorem dTracks (h : Inside o) : D (base M) (Tracks o) := by
  let P := fun (u t : M.obj) => Computes o (val M t) ∧
    ∀ z : N M, M.mem (M.ordered (lo z).v (hi z).v) u ↔ ∃ w, val M t (cp z w) = 0
  have d : D (base M) (fun u => ∃ t, P u t) := by
    apply D.ex
    have r := V.last (base M)
    apply D.and (D.comp (FnV.fixed h) (FnV.rd r))
    apply D.allN
    let z := Num.norm (V.last (base M).up)
    apply D.iff ((z.lo.v.ord z.hi.v).mem (V.root M).up.up)
    apply D.exN
    exact (Num.val r.up.up (z.up.cp (Num.norm (V.last _)))).eq (Num.const 0)
  apply d.congr
  intro u
  constructor
  · rintro ⟨t,ht,e⟩
    exact ⟨_,ht,fun i => app_iff.trans (e i)⟩
  · rintro ⟨t,ht,e⟩
    refine ⟨graphOf t,?_⟩
    unfold P
    rw [ht.1.graph.fun_eq]
    exact ⟨ht,fun i => app_iff.symm.trans (e i)⟩

theorem computes_mul (h : Computes o f) (k : Computes o g) :
    Computes o (fun i => times (f i) (g i)) :=
  k.loop (s:=fun i _ y => plus y (f i)) (Computes.kon 0)
    (Computes.ident.right.right.add (h.ap Computes.ident.left))

def sqpair (a b : N M) :=
  if a < b then plus (times b b) a else plus (plus (times a a) a) b

theorem computes_pair (h : Computes o f) (k : Computes o g) :
    Computes o (fun i => sqpair (f i) (g i)) :=
  h.iflt k ((computes_mul k k).add h) (((computes_mul h h).add h).add k)

theorem pair_iff (a b : N M) {p : M.obj} : pairCode a.v b.v p ↔ p = (sqpair a b).v := by
  constructor
  · rintro ⟨_,_,_,⟨l,u,h,e⟩|⟨l,u,v,h,k,e⟩⟩
    · rw [(mul_iff b b).mp h] at e
      rw [sqpair,ite_eq_left (show a < b from l)]
      exact (add_iff _ _).mp e
    · rw [(mul_iff a a).mp h] at k
      rw [(add_iff _ _).mp k] at e
      rw [sqpair,ite_eq_right (show ¬ a < b from l)]
      exact (add_iff _ _).mp e
  · rintro rfl
    refine ⟨nat_iff.mpr a.ok,nat_iff.mpr b.ok,nat_iff.mpr (sqpair _ _).ok,?_⟩
    unfold sqpair
    split
    · rename_i l
      exact .inl ⟨l,_,(mul_iff b b).mpr rfl,(add_iff _ _).mpr rfl⟩
    · rename_i l
      exact .inr ⟨l,_,_,(mul_iff a a).mpr rfl,(add_iff _ _).mpr rfl,(add_iff _ _).mpr rfl⟩

theorem sd_pair (h : Computes o f) (k : Computes o g) {r : Fn M} (e : Computes o r) :
    SD o (fun i => pairCode (f i).v (g i).v (r i).v) :=
  (SD.eq e (computes_pair h k)).congr fun i => by
    rw [pair_iff]
    exact ⟨congrArg N.v,N.ext⟩

theorem track_from {u : M.obj} {R : M.obj → M.obj → Prop} (r : realizes u R)
    (s : SD o (fun z => R (lo z).v (hi z).v)) : Tracks o u :=
  s.congr fun _ => (r.2 _ _ (nat_iff.mpr (N.ok _)) (nat_iff.mpr (N.ok _))).symm

theorem track_basic {u : M.obj} (b : basic u) : Tracks o u := by
  have x : Computes o (fun i => i) := Computes.ident
  rcases b with b|b|b|b
  · exact track_from b ((SD.eq x.right (Computes.kon 0)).congr fun _ => by
      rw [zero_iff]; exact ⟨congrArg N.v,N.ext (y:=0)⟩)
  · exact track_from b ((SD.eq x.right x.left.succ).congr fun _ => by
      rw [succ_iff]; exact ⟨congrArg N.v,N.ext (y:=S _)⟩)
  · apply track_from b
    have s : SD o (fun z => ∃ j : N M, pairCode (hi z).v j.v (lo z).v) :=
      SD.ex (R:=fun z j => pairCode (hi z).v j.v (lo z).v)
        (sd_pair x.left.right x.right x.left.left)
    exact s.congr fun _ => ⟨fun ⟨j,h⟩ => ⟨j.v,h⟩,fun ⟨j,h⟩ => ⟨⟨j,nat_iff.mp h.2.1⟩,h⟩⟩
  · apply track_from b
    have s : SD o (fun z => ∃ j : N M, pairCode j.v (hi z).v (lo z).v) :=
      SD.ex (R:=fun z j => pairCode j.v (hi z).v (lo z).v)
        (sd_pair x.right x.left.right x.left.left)
    exact s.congr fun _ => ⟨fun ⟨j,h⟩ => ⟨j.v,h⟩,fun ⟨j,h⟩ => ⟨⟨j,nat_iff.mp h.1⟩,h⟩⟩

theorem output_nat {u x y : M.obj} (p : partialGraph u) (a : app u x y) : M.mem y M.omega := by
  obtain ⟨i,b,_,h,e⟩ := p.1 _ (app_iff.mp a)
  have d := op_inj (ordered_iff.mp e)
  exact d.2.symm ▸ (nat_iff.mp h)

variable {u v t : M.obj}

theorem track_product (a : Tracks o u) (b : Tracks o v)
    (w : realizes t (fun x y => ∃ j k, app u x j ∧ app v x k ∧ pairCode j k y)) :
    Tracks o t := by
  let R := fun (z i : N M) j => app u (lo z).v i.v ∧ app v (lo z).v (N.v j) ∧ pairCode i.v j.v (hi z).v
  have x : Computes o (fun i => i) := Computes.ident
  have s : SD o (fun z => ∃ i j, R z i j) := by
    apply SD.ex
    apply SD.ex
    exact (a.ap x.left.left.left x.left.right).and
      ((b.ap x.left.left.left x.right).and (sd_pair x.left.right x.right x.left.left.right))
  apply track_from w
  apply s.congr
  intro z
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i.v,j.v,h⟩
  · rintro ⟨i,j,g,f,c⟩
    exact ⟨⟨i,nat_iff.mp c.1⟩,⟨j,nat_iff.mp c.2.1⟩,g,f,c⟩

theorem track_comp (a : Tracks o u) (b : Tracks o v) (p : partialGraph v)
    (w : realizes t (fun x y => ∃ z, app v x z ∧ app u z y)) : Tracks o t := by
  have x : Computes o (fun i => i) := Computes.ident
  have s : SD o (fun z => ∃ j : N M, app v (lo z).v j.v ∧ app u j.v (hi z).v) := by
    apply SD.ex
    exact (b.ap x.left.left x.right).and (a.ap x.right x.left.right)
  apply track_from w
  exact s.congr fun _ => ⟨fun ⟨i,h⟩ => ⟨i.v,h⟩,fun ⟨i,h,k⟩ => ⟨⟨i,output_nat p h⟩,h,k⟩⟩

theorem tracks_total (a : Tracks o u) (h : Graph f u) : Computes o f := by
  obtain ⟨z,d,e⟩ := a
  have x : Computes o (fun i => i) := Computes.ident
  have chk := d.ap ((x.left.pair x.right.left).pair x.right.right)
  have ex (i : N M) : ∃ j, z (cp (cp (lo (cp i j)) (lo (hi (cp i j)))) (hi (hi (cp i j)))) = 0 := by
    obtain ⟨w,hw⟩ := (e (cp i (f i))).mp (by simp only [lo_cp,hi_cp,graph_app h])
    exact ⟨cp (f i) w,by simpa only [lo_cp,hi_cp] using hw⟩
  obtain ⟨r,dr,m⟩ := find chk ex
  apply dr.left.cong
  intro i
  have eq := (e (cp i (lo (r i)))).mpr ⟨hi (r i),by simpa only [lo_cp,hi_cp] using m i⟩
  simp only [lo_cp,hi_cp,graph_app h] at eq
  exact N.ext eq

end IU862.Native.Bridge.Partial
end
