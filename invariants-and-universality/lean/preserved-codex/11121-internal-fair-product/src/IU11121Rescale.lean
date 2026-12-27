import IU11121SumBounds
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

theorem grid_bridge (P : N V → N V) (k : N V) (hb : 0 < B) (hd : 0 < D)
    (lt : A*D < C*B) (est : ∀ m, 0 < m → C*m ≤ (P m+k)*D) :
    ∃ m, 0 < m ∧ A*m < P m*B := by
  let m := B*D*(k+1)
  have hm : 0 < m := times_pos (times_pos hb hd) (next_pos _)
  have t : C*B*(k+1) ≤ P m+k := by
    apply le_of_not_gt
    intro bad
    have eq : C*B*(k+1)*D = C*m := by unfold m; ring
    exact (times_lt bad hd).not_ge (eq.symm ▸ est m hm)
  have s := (gap_scale lt k).trans_le t
  have h : A*D*(k+1) < P m := lt_of_not_ge fun l => s.not_ge (add_le_add_left l k)
  exact ⟨m,hm,by rw [show A*m = A*D*(k+1)*B by unfold m; ring]; exact times_lt h hb⟩

theorem reflects_grid (cx : Cut V.toSets x) (h : V.mem (frac A B) x) (hb : 0 < B)
    (P : N V → N V) (k : N V) (est : ∀ m, 0 < m → idx V x m ≤ P m+k) :
    ∃ m, 0 < m ∧ A*m < P m*B := by
  obtain ⟨_,r,mr,lt⟩ := cx.2.1 _ h
  obtain ⟨a,b,_,bp,rfl⟩ := read_pos (cx.2.1 _ mr).1
  refine grid_bridge P (k+1) hb bp ((frac_lt hb bp).mp lt) ?_
  intro m hm
  rw [← add_assoc]
  exact (fraction_bound cx bp hm mr).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left (est m hm) 1) bp.le)

theorem reflect_sub (cx : Cut V.toSets x) (cy : Cut V.toSets y) (k : N V)
    (est : ∀ m, 0 < m → idx V x m ≤ idx V y m+k) : V.sub x y := by
  intro q h
  obtain ⟨a,b,ap,bp,rfl⟩ := read_pos (cx.2.1 _ h).1
  obtain ⟨m,hm,s⟩ := reflects_grid cx h bp (idx V y) k est
  exact fraction_lower cy ap bp hm s

theorem small_eq (cx : Cut V.toSets x) (cy : Cut V.toSets y) (k l : N V)
    (est : ∀ m, 0 < m → idx V x m ≤ idx V y m+k ∧ idx V y m ≤ idx V x m+l) : x = y :=
  sub_eq (V := V) (reflect_sub cx cy k (fun m hm => (est m hm).1))
    (reflect_sub cy cx l (fun m hm => (est m hm).2))

theorem witness_to_cut (cx : Cut V.toSets x) (cy : Cut V.toSets y) (cz : Cut V.toSets z)
    (k : N V) (lo : ∀ m, 0 < m → idx V x m+idx V y m ≤ idx V z m+k)
    (pr : PosRat V.toSets r) (w : PlusWitness V x y r) : V.mem r z := by
  obtain ⟨a,b,ap,bp,rfl⟩ := read_pos pr
  obtain ⟨p,q,t,h,u,s,l⟩ := w
  have pt : PosRat V.toSets t := by
    obtain ⟨_,_,_,_,_,_,num,den,_,_,_,_,_,_,⟨hn,hd,ne,eq⟩⟩ := s
    refine ⟨_,_,⟨hn,hd,ne,eq⟩,?_⟩
    subst t
    have lt := (frac_lt bp (show (0:N V) < ⟨den,hd⟩ from N.pos.mpr ne) (C := (⟨num,hn⟩ : N V))).mp l
    intro bad
    rw [show (⟨num,hn⟩ : N V) = (0 : N V) from N.ext (a := (⟨num,hn⟩ : N V)) (b := 0) bad,zero_mul] at lt
    exact lt.not_ge (N.nonneg _)
  obtain ⟨v,pv,av,vt⟩ := rate_between pr pt l
  obtain ⟨i,j,_,jp,rfl⟩ := read_pos pv
  obtain ⟨d,hd,ineq⟩ := grid_bridge (idx V z) (k+2) bp jp ((frac_lt bp jp).mp av) (by
    intro d hd
    rw [← add_assoc]
    exact (witness_bound cx cy hd jp ⟨p,q,t,h,u,s,vt⟩).le.trans
      (mul_le_mul_of_nonneg_right (add_le_add_left (lo d hd) 2) jp.le))
  exact fraction_lower cz ap bp hd ineq

end
end IU11121.ProductSpace

