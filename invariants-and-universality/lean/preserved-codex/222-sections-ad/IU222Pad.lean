import IU222Payments
/- Read a finite chart on the original row domain. Every unused address t
below n is padded by bit n+t of one fixed existing row. These sites are
distinct from each other and from all occupied addresses below n. The
SitesOnly property makes the padding irrelevant to success. -/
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

variable {B : Real M} {k : N M} {d : Fn M} {z : M.obj}

def owner (M : Model.{u}) (I e z : M.obj) (t : N M) :=
  pick z (fun i => M.mem i I ∧ ∃ j, t = cp (serial M e i) j)

theorem ownerD (I e z : M.obj) (a : Num A i) :
    V A (fun v => owner M I e z (i v)) := by
  apply V.pick (r:=fun v y => M.mem y I ∧ ∃ j, i v = cp (serial M e y) j) (V.const _)
  apply D.and ((V.last A).mem (V.const _))
  apply D.exN
  exact a.up.up.eq ((Num.norm ((V.const e).rd (V.last A).up)).cp (Num.norm (V.last _)))

theorem owner_at (h : Numbered M I e) {i} (v : M.mem i I) (z : M.obj) (j : N M) :
    owner M I e z (cp (serial M e i) j) = i := by
  unfold owner
  apply pick_spec ⟨v,j,rfl⟩
  rintro y ⟨t,w,a⟩
  exact (site_inj h v t a).1.symm

theorem owner_mem (h : Numbered M I e) (u : M.mem z I) (t : N M) :
    M.mem (owner M I e z t) I := by
  by_cases a : Used M I e t
  · obtain ⟨i,v,j,rfl⟩ := a
    rwa [owner_at h v]
  rcases (pick_iff z (fun i => M.mem i I ∧ ∃ j, t = cp (serial M e i) j)
    (owner M I e z t)).mp rfl with ⟨p,_⟩|⟨p,_⟩
  · exact p.1
  · rwa [p]

def coord (M : Model.{u}) (I e : M.obj) (n t : N M) :=
  if Used M I e t then hi t else plus n t

theorem coordD (I e : M.obj) (a : Num A i) (b : Num A j) :
    Num A (fun v => coord M I e (i v) (j v)) :=
  Num.cond (usedD I e b) b.hi (a.add b)

theorem coord_inj (h : Numbered M I e) {t v n : N M} (l : t < n) (r : v < n)
    (a : owner M I e z t = owner M I e z v)
    (c : coord M I e n t = coord M I e n v) : t = v := by
  unfold coord at c
  split at c
  next t' =>
    obtain ⟨i,hi,j,rfl⟩ := t'
    rw [hi_cp] at c
    split at c
    next v' =>
      obtain ⟨y,hy,w,rfl⟩ := v'
      rw [hi_cp] at c
      rw [owner_at h hi,owner_at h hy] at a
      rw [a,c]
    next =>
      have bad := llt (cpR (serial M e i) j) l
      exact (nlt (leP _ _) (c ▸ bad)).elim
  next =>
    split at c
    next v' =>
      obtain ⟨y,hy,w,rfl⟩ := v'
      rw [hi_cp] at c
      have bad := llt (cpR (serial M e y) w) r
      exact (nlt (leP _ _) (c.symm ▸ bad)).elim
    next => exact cancel c

def wordAt (M : Model.{u}) (I e z r : M.obj) (n : N M) :=
  tape fun t => bit (IU222FO.row M r (owner M I e z t)) (coord M I e n t)

theorem word_bit (I e z r : M.obj) (n t : N M) :
    bit (wordAt M I e z r n) t =
      bit (IU222FO.row M r (owner M I e z t)) (coord M I e n t) := by
  let u := Num.norm (V.root M)
  have a : Inside (fun t => bit (IU222FO.row M r (owner M I e z t)) (coord M I e n t)) :=
    graph_exists (bitD (RV.view ((V.const r).rd (ownerD I e z u))) (coordD I e (Num.const _) u))
  exact (a.bit_tape _).trans (bit_bool _ _)

theorem word_same (h : Numbered M I e) (z : M.obj) (x : Real M) (n : N M) :
    Same I e x (wordAt M I e z (sample I e x) n) n := by
  rintro _ _ ⟨i,v,j,rfl⟩
  rw [word_bit,owner_at h v,coord,ite_eq_left
    (show Used M I e (cp (serial M e i) j) from ⟨i,v,j,rfl⟩),hi_cp,sample_bit v]

theorem assemble (h : Numbered M I e) (hz : M.mem z I) (s : SitesOnly I e B)
    (a : Inside d) {C L W : M.obj} (p : Budget M C L W k)
    (active : ∀ v : N M, M.mem v.v C ↔ ∃ i w, v = cp i w ∧ wins B k d i w)
    (l : ∀ i w, val M L (cp i w) = length k d i) :
    Cover M I (fun r => ∃ x, sample I e x = r ∧ OpenAt B (S k) x) k := by
  let m := Num.norm (V.root M)
  obtain ⟨A,u⟩ := seq_exists M (f:=fun v => owner M I e z (hi v)) (ownerD I e z m.hi)
  obtain ⟨T,t⟩ := graph_exists (t:=fun v =>
    coord M I e (length k d (lo (lo v))) (hi v)) (coordD I e (lengthD a _ m.lo.lo) m.hi)
  obtain ⟨X,b⟩ := seq_exists M (f:=fun v => (unword (hi v)).v) (unwordD m.hi).v
  refine ⟨C,L,W,A,T,X,p,?_,?_⟩
  · intro v hv
    obtain ⟨i,w,rfl,_⟩ := (active _).mp hv
    simp only [Sites,l,u,t.fun_eq,hi_cp,lo_cp]
    exact ⟨fun y _ => owner_mem h hz y,fun _ _ f g => coord_inj h f g⟩
  rintro _ _ ⟨x,rfl,y⟩
  obtain ⟨i,v⟩ := chunk_cover a k y
  let n := length k d i
  let q := wordAt M I e z (sample I e x) n
  let w := Cyl q n
  have ok : wins B k d i w := ⟨q,rfl,chunk_same s (word_same h z x n) v⟩
  refine ⟨cp i w,(active _).mpr ⟨i,w,rfl,ok⟩,?_⟩
  rw [l]
  intro j hj
  have readBit : IU222FO.row M X (cp i w).v = unword w := by
    rw [IU222FO.row,b,hi_cp,view_eq]
  rw [readBit]
  simp only [u,t.fun_eq,hi_cp,lo_cp]
  exact (word_bit _ _ _ _ n j).symm.trans (agreeCyl (unword_cyl (Cyl q n)) _ hj)

end IU222FO.Dyadic
