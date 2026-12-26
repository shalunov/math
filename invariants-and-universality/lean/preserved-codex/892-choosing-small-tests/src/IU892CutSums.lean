import IU892RationalOrder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
universe u
section
open IU823FO IU821FO
variable {M : Model.{u}}
theorem times_plus (a b c : N M) :
    times (plus a b) c = plus (times a c) (times b c) := by
  apply D.ind (r:=fun i => times (plus a i) c = plus (times a c) (times i c)) _ _ _ b
  · apply Num.eq
    · apply timesD <;> fd
    · apply Num.add <;> apply timesD <;> fd
  · rw [p0,time_zero,p0]
  · intro i h; rw [ps,time_succ,h,add_assoc,time_succ]

theorem times_flip (a b : N M) : times a (S b) = plus (times a b) a := by
  apply D.ind (r:=fun i => times i (S b) = plus (times i b) i) _ _ _ a
  · apply Num.eq
    · apply timesD <;> fd
    · apply Num.add
      · apply timesD <;> fd
      · fd
  · rw [time_zero,time_zero,p0]
  · intro i h
    rw [time_succ,h,time_succ,ps,ps,add_assoc,add_assoc,comm i b]

theorem times_right_zero (a : N M) : times a 0 = 0 := by
  apply D.ind (r:=fun i => times i 0 = 0) _ _ _ a
  · apply Num.eq
    · apply timesD <;> fd
    · fd
  · rw [time_zero]
  · intro i h; rw [time_succ,p0,h]

theorem times_comm (a b : N M) : times a b = times b a := by
  apply D.ind (r:=fun i => times i b = times b i) _ _ _ a
  · apply Num.eq <;> apply timesD <;> fd
  · rw [time_zero,times_right_zero]
  · intro i h; rw [time_succ,h,times_flip]

theorem times_assoc (a b c : N M) : times (times a b) c = times a (times b c) := by
  apply D.ind (r:=fun i => times (times i b) c = times i (times b c)) _ _ _ a
  · apply Num.eq
    · apply timesD
      · apply timesD <;> fd
      · fd
    · apply timesD
      · fd
      · apply timesD <;> fd
  · rw [time_zero,time_zero,time_zero]
  · intro i h; rw [time_succ,times_plus,h,time_succ]

theorem times_one (a : N M) : times 1 a = a := by
  change times (S 0) a = a
  rw [time_succ,time_zero,zp]

theorem times_pow (a n : N M) : times a (pow n) = stretch a n := by
  rw [times_comm]
  apply D.ind (r:=fun i => times (pow i) a = stretch a i) _ _ _ n
  · apply Num.eq
    · apply timesD
      · apply stretchD <;> fd
      · fd
    · apply stretchD <;> fd
  · rw [pow,stretch_zero,stretch_zero,times_one]
  · intro i h; unfold pow at *; rw [stretch_s,times_plus,h,stretch_s]
end

open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
variable {X : Type u} [L.Structure X] {w a b mu c v : X}
variable (Z : ZF X) (hw : Omega w) (hm : Probability mu c w)
local notation "B" => native Z hw

theorem rat (m d : N B) (d0 : (0 : N B) < d) : RatCode m.v d.v w :=
  ⟨m.ok,d.ok,_,d0⟩

include hm in
theorem sum_bound (ha : BorelSet a c w) (hb : BorelSet b c w)
    (dis : DisjointIn a b) (hv : JoinSet v a b) (i j d : N B)
    (la : ¬ PositiveAt mu a i.v d.v) (lb : ¬ PositiveAt mu b j.v d.v) :
    ¬ PositiveAt mu v (plus i j).v d.v := by
  intro p
  have pd := p.ratCode hm
  obtain ⟨s,hs,F,cut,_,_,add,_⟩ := hm
  obtain ⟨A,ga⟩ := F.2.1 _ ((hs _).mpr ha)
  obtain ⟨B',gb⟩ := F.2.1 _ ((hs _).mpr hb)
  obtain ⟨V,gv,h⟩ := p
  obtain ⟨l,m,n,k,⟨mw,lw,_⟩,nw,kw,ma,nb,q,t⟩ :=
    (add _ _ _ _ _ _ ga gb dis hv gv _ _ pd).mp h
  let L : N B := ⟨l,lw⟩
  let M : N B := ⟨m,mw⟩
  let T : N B := ⟨n,nw⟩
  let K : N B := ⟨k,kw⟩
  have bound {x r} (G : Get mu x r) (a u : N B)
      (l' : ¬ PositiveAt mu x a.v d.v) (p' : EmptySet u.v ∨ Get r u.v L.v) :
      times u d ≤ times a L := by
    rcases p' with p'|p'
    · have eq : u = 0 := IU823FO.N.ext (Z.uniqEmpty p' (zero_empty Z hw))
      rw [eq,time_zero]; exact IU823FO.zle _
    exact (IU823FO.total _ _).resolve_right fun lt => l' ⟨_,G,
      (cut _ _ G).2.1 _ _ _ _ ⟨a.ok,d.ok,pd.2.2⟩ p' ((rat_cmp Z hw _ _ _ _).mpr lt)⟩
  have lt := (rat_cmp Z hw (plus i j) d K L).mp t
  rw [sum_read Z hw K M T q,times_plus,times_plus] at lt
  exact IU823FO.nlt (IU821FO.sum_mono (bound ga i M la ma) (bound gb j T lb nb)) lt

#print axioms sum_bound
#print axioms times_pow
end IU892Transfer
