import RR.ModelContract
import RR.ModelJointLaw

/-! Reading the two directions of a recovered record. The intermediate
certificate is an internal verifier, so it can be composed without turning
the record itself into a decidable set. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i j : Γ → N M}
variable {O X Y Z R r s : Real M} {g : Real M → Real M} {a b : Fn M}

theorem null_le (O : Real M) : TLe (blank M) O :=
  (kon 0).cong (fun i => (zero_bit _ i).symm)

theorem graph_spec (X : Real M) (i : N M) :
    bit (Listing.graph X) i = 1 ↔ bit X (lo i) = hi i := by
  have d : Inside (codeFn (bit X)) :=
    graph_exists (Num.cond ((bitD (RV.const X) (Num.norm (V.root M)).lo).eq
      (Num.norm (V.root M)).hi) (Num.const _) (Num.const _))
  rw [Listing.graph,code,d.bit_tape]
  by_cases u : bit X (lo i) = hi i <;> simp [codeFn,u,Ne.symm nz]

theorem graph_le (u : TLe X O) : TLe (Listing.graph X) O :=
  read_tape ((Check.eq (Computes.ap u ident.left) ident.right).congr
    (fun _ => (graph_spec _ _).symm))

theorem showsD (d : Num A i) (u : RV A x) :
    D A (fun z => Shows (i z) (x z)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt d.up.lo).imp ((bitD u.up (d.up.look j)).eq (Num.const 1))

theorem firesD (p : Op M) (u : RV A x) (d : Num A i) (v : Num A j) :
    D A (fun z => Fires p (x z) (i z) (j z)) :=
  (p.test.localPred (d.cp v)).and (showsD ((FnV.fixed p.asks.1).call (d.cp v)) u)

theorem hitsD (p : Op M) (u : RV A x) (d : Num A i) :
    D A (fun z => Hits p (x z) (i z)) :=
  D.exN (r:=fun z w => Fires p (x z) (i z) w)
    (firesD p u.up d.up (Num.norm (V.last A)))

theorem listed (p : Op M) (X : Real M) (i : N M) :
    bit (Listing.run p X) i = 1 ↔ Hits p X i := by
  have d : Inside (fun j => if Hits p X j then (1 : N M) else 0) :=
    graph_exists (Num.cond (hitsD p (RV.const X) (Num.norm (V.root M)))
      (Num.const _) (Num.const _))
  rw [Listing.run,d.bit_tape]
  by_cases u : Hits p X i <;> simp [u,Ne.symm nz]

/-- A presentation of a set as a projection, with a total verifier on
the donor machine. -/
def Scans (O X : Real M) :=
  ∃ P : N M → N M → Prop, Check (bit O) (fun z => P (lo z) (hi z)) ∧
    ∀ i, bit X i = 1 ↔ ∃ t, P i t

theorem scans_iff : Scans O X ↔ ∃ e, Codes O X e := by
  constructor
  · rintro ⟨P,h,d⟩
    obtain ⟨e,p⟩ := Finite.compile h
    refine ⟨e,fun i => (d i).trans ⟨?_,?_⟩⟩
    · rintro ⟨j,u⟩
      obtain ⟨t,g,b⟩ := (p (cp i j) 0).mpr (by simp only [lo_cp,hi_cp,zero_test,u])
      exact ⟨cp t j,by simp only [HaltCert,lo_cp,hi_cp]; exact ⟨g,b⟩⟩
    rintro ⟨t,u,b⟩
    rw [lo_cp,hi_cp] at b
    have z := (p _ _).mp ⟨_,u,b⟩
    simp only [lo_cp,hi_cp,zero_test] at z
    exact ⟨_,z⟩
  rintro ⟨e,u⟩
  exact ⟨fun i t => HaltCert O (cp e i) t,certPC ((kon e).pair ident.left) ident.right,u⟩

theorem scans_of_le (h : TLe X O) : Scans O X :=
  ⟨fun i _ => bit X i = 1,Check.eq (Computes.ap h ident.left) (kon 1),
    fun _ => ⟨fun u => ⟨0,u⟩,fun ⟨_,u⟩ => u⟩⟩

theorem Scans.join_right (u : Scans O X) (v : TLe Y O) : Scans O (join X Y) := by
  obtain ⟨P,d,h⟩ := u
  let Q := fun i t => if hi (div2 i) = 0 then P (lo (div2 i)) t
    else bit Y (lo (div2 i)) = 1
  let k := (compDiv (bit O)).ap ident.left
  refine ⟨Q,Finite.selectPC (Check.eq k.right (kon 0))
    ((d.pre (k.left.pair ident.right)).congr (fun _ => by simp))
    (Check.eq (Computes.ap v k.left) (kon 1)),?_⟩
  intro i
  rcases parity i with ⟨j,rfl|rfl⟩
  · simp only [Q,div_even,hi_cp,lo_cp,ite_true]
    rw [ev,(join_spec X Y j).1,h]
  simp only [Q,div_odd,hi_cp,lo_cp,ite_eq_right nz]
  rw [ev,(join_spec X Y j).2]
  exact ⟨fun e => ⟨0,e⟩,fun ⟨_,e⟩ => e⟩

/-- A single internal table of certificates suffices even for a nonstandard
number of simultaneous existential queries. -/
theorem finite_witness {P : N M → N M → Prop} (d : SeqDef M P) (n : N M)
    (v : ∀ i, i < n → ∃ t, P i t) :
    ∃ w, ∀ i, i < n → P i (look w i) := by
  let f := fun i => minim (P i)
  have z : Inside f := graph_exists (minD (P:=fun b => P (asN M b))
    (d (Num.norm (V.root M)).up (Num.norm (V.last (base M)))))
  refine ⟨tab n f,fun i l => ?_⟩
  rw [look_tab z l]
  exact (min_spec (d.row i) (v i l)).1

theorem decodes {P : N M → N M → Prop} (d : Check (bit O) (fun z => P (lo z) (hi z))) :
    SeqDef M P := by
  intro Γ A i j h k
  simpa only [lo_cp,hi_cp] using d.localPred (h.cp k)

theorem Scans.through (u : Scans O X) (v : Below Y X) : Scans O Y := by
  obtain ⟨p,rfl⟩ := v
  obtain ⟨P,d,h⟩ := u
  let Q := fun i t => p.live (cp i (lo t)) ∧ ∀ j, j < lo (p.need (cp i (lo t))) →
    P (look (p.need (cp i (lo t))) j) (look (hi t) j)
  have c : Computes (bit O) p.need := Computes.trans (null_le O) p.asks
  have l : Check (bit O) p.live := Computes.trans (null_le O) p.test
  have e := ident (o:=bit O) |>.left.pair ident.right.left
  have w := c.ap e
  refine ⟨Q,(l.pre e).both ?_,?_⟩
  · apply checkEvery _ w.left
    exact (d.pre (((w.ap ident.left).look ident.right).pair
      (ident.left.right.right.look ident.right))).congr fun _ => by simp
  intro i
  rw [listed]
  constructor
  · rintro ⟨t,b,f⟩
    let r := p.need (cp i t)
    obtain ⟨a,y⟩ := finite_witness (P:=fun j => P (look r j))
      (fun i j => decodes d ((Num.const _).look i) j) (lo r)
      (fun i w => (h _).mp (f i w))
    exact ⟨cp t a,by simp only [Q,lo_cp,hi_cp]; exact ⟨b,y⟩⟩
  rintro ⟨t,b,f⟩
  exact ⟨lo t,b,fun j z => (h _).mpr ⟨_,f j z⟩⟩

theorem scans_graph : Scans O (Listing.graph X) ↔ TLe X O := by
  refine ⟨?_,fun u => scans_of_le (graph_le u)⟩
  rintro ⟨P,d,h⟩
  obtain ⟨t,c,g⟩ := choose_check (o:=bit O)
    (P:=fun i w => P (cp i (lo w)) (hi w))
    ((d.pre ((ident.left.pair ident.right.left).pair ident.right.right)).congr
      (fun _ => by simp)) (by
        intro i
        obtain ⟨w,l⟩ := (h (cp i (bit X i))).mp
          ((graph_spec X _).mpr (by simp))
        exact ⟨cp (bit X i) w,by simpa using l⟩)
  apply c.left.cong
  intro i
  have u := (graph_spec X _).mp ((h _).mpr ⟨_,g i⟩)
  rw [lo_cp,hi_cp] at u
  exact u.symm

/-- Both reductions are used here. The fixed record is positively accessible
from the actual output but cannot even be enumerated by the input name. -/
theorem read_record (v : Recovers g R r) (l : TLe r X)
    (u : TLe X (g r)) (s : ¬TLe (g r) X) :
    Scans (g r) (join R (Listing.graph r)) ∧ ¬Scans X R := by
  have h := l.trans u
  have j := join_le h (TLe.refl (g r))
  refine ⟨((scans_of_le (graph_le j)).through v.1).join_right (graph_le h),?_⟩
  intro b
  have q := scans_graph.mp ((b.join_right (graph_le l)).through v.2)
  exact s ((join_r _ _).trans q)

theorem exclude_record (v : Recovers g R r) (l : TLe r X)
    (u : TLe X (g r)) (s : ¬TLe (g r) X) {B : Real M} (b : Scans X B) :
    ¬Below R B :=
  fun d => (read_record v l u s).2 (b.through d)

theorem recover_tape (v : Recovers g R r) (l : TLe r X)
    (u : TLe X (g r)) (t : Below (Listing.graph s) (join R (Listing.graph r))) :
    TLe s (g r) := by
  have h := l.trans u
  have j := join_le h (TLe.refl (g r))
  exact scans_graph.mp ((((scans_of_le (graph_le j)).through v.1).join_right
    (graph_le h)).through t)

end RR.Internal.Consumer
