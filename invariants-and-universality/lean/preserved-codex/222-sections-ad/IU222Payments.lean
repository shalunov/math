import IU222Chunks
/- Realize all payments in the original Budget predicate. At index i the
prefix has k+i zeros and a one, followed by the selected suffix. Each
successful word gets a separate payment, with exactly its chart length. -/
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Dyadic
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
variable {I J U e : M.obj}

variable {B : Real M} {k : N M} {d : Fn M} {g : M.obj}

def pay (M : Model.{u}) (g : M.obj) (k i w t : N M) :=
  if t < plus k i then 0 else if t = plus k i then 1 else
    bit (unword (IU821FO.row M g i w)) (IU823FO.offset (S (plus k i)) t)

theorem payD (g : M.obj) (k : N M) (p : Num A i) (q : Num A j) :
    FnV A (fun v => pay M g k (i v) (j v)) := by
  let u := Num.norm (V.last A)
  let z := (Num.const k).add p.up
  apply Num.cond (u.lt z) (Num.const _)
  apply Num.cond (u.eq z) (Num.const _)
  apply bitD (unwordD ((rowD (V.const g) p.up).call q.up))
  unfold IU823FO.offset; apply Num.pick
  exact u.up.eq (z.s.up.add (Num.norm (V.last _)))

theorem pay_split (p : ∀ i, Injection (wins B k d i) (Level (d i)) (IU821FO.row M g i))
    {i j w v : N M} (h : wins B k d i w) (r : wins B k d j v)
    (ne : cp i w ≠ cp j v) :
    ∃ t, t < length k d i ∧ t < length k d j ∧
      ¬ (pay M g k i w t ≠ 0 ↔ pay M g k j v t ≠ 0) := by
  have lt (i) : plus k i < length k d i := Sle.mp (leP _ _)
  rcases total i j with (rfl|a)|a
  · apply byContradiction; intro no
    apply ne
    have x := (p i).1 _ h
    have y := (p i).1 _ r
    apply congrArg (cp i)
    apply (p i).2 _ _ h r
    apply lev_agree x y
    intro t ht
    let u := plus (S (plus k i)) t
    have hu : plus k i < u := Sle.mp (leP _ _)
    have a : u < length k d i := strictR _ ht
    have eq : pay M g k i w u ≠ 0 ↔ pay M g k i v u ≠ 0 :=
      byContradiction (fun e => no ⟨u,a,a,e⟩)
    simp only [pay,ite_eq_right (nlt (le_of_lt hu)),ite_eq_right (ne_of_lt hu).symm,
      show IU823FO.offset (S (plus k i)) u = t from offset_eq _ _] at eq
    rcases bit_cases (unword (IU821FO.row M g i w)) t with e|e <;>
      rcases bit_cases (unword (IU821FO.row M g i v)) t with f|f <;>
      simp [e,f,nz] at eq ⊢
  · have u := strictR k a
    exact ⟨_,lt i,trans u (lt j),by simp [pay,ir,u,nz]⟩
  · have u := strictR k a
    exact ⟨_,trans u (lt i),lt j,by simp [pay,ir,u,nz]⟩

theorem reserve (a : Inside d)
    (p : ∀ i, Injection (wins B k d i) (Level (d i)) (IU821FO.row M g i)) :
    ∃ A L W, Budget M A L W k ∧
      (∀ v : N M, M.mem v.v A ↔ ∃ i w, v = cp i w ∧ wins B k d i w) ∧
      ∀ i w, val M L (cp i w) = length k d i := by
  obtain ⟨C,e⟩ := sep M.omega (p:=fun z => ∃ i w, z = (cp i w).v ∧ wins B k d i w) (by
    apply D.exN; apply D.exN
    let i := (Num.norm (V.last (base M))).up
    let w := Num.norm (V.last (base M).up)
    exact ((V.root M).up.up.eq (i.cp w).v).and (winsD a B k i w))
  have active (v : N M) : M.mem v.v C ↔ ∃ i w, v=cp i w ∧ wins B k d i w := by
    rw [e,and_iff_right v.ok]
    exact ⟨fun ⟨i,w,r,t⟩ => ⟨i,w,N.ext r,t⟩,fun ⟨i,w,r,t⟩ => ⟨i,w,congrArg _ r,t⟩⟩
  let n := Num.norm (V.root M)
  obtain ⟨L,l⟩ := graph_exists (t:=fun v => length k d (lo v)) (lengthD a _ n.lo)
  obtain ⟨W,u⟩ := seq_exists M (f:=fun v => (tape (pay M g k (lo v) (hi v))).v)
    (payD g k n.lo n.hi).tape.v
  have eq (i w t : N M) : M.mem t.v (read M W (cp i w).v) ↔ pay M g k i w t ≠ 0 := by
    rw [u,lo_cp,hi_cp]
    exact ((payD g k (Num.const (A:=base M) i) (Num.const w)).internal M.empty).spec.2 _
  have size (i w) : val M L (cp i w) = length k d i := by simp only [l.fun_eq,lo_cp]
  refine ⟨C,L,W,⟨?_,?_⟩,active,size⟩
  · intro v hv
    obtain ⟨i,w,rfl,_⟩ := (active _).mp hv
    rw [size]
    refine ⟨ll (leP _ _) (le_of_lt (Sle.mp (leP _ _))),fun t ht => ?_⟩
    rw [eq,pay,ite_eq_left (tll ht (leP _ _))]
    exact fun h => h rfl
  intro v z hv hz lt
  obtain ⟨i,w,rfl,h⟩ := (active _).mp hv
  obtain ⟨j,y,rfl,r⟩ := (active _).mp hz
  simp only [size,eq]
  exact pay_split p h r (ne_of_lt lt)

end IU222FO.Dyadic
