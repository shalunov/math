import IU222RealSections
/- Transform an arbitrary row-cylinder cover into an open tape test.
At each finite level use the least matching live cylinder. Shuffle its
distinct sites to the front and replace their known bits with the payment
prefix. The common k zero bits store an arbitrary k-bit word. This gives
the exact internal injection witnessing the cost bound. -/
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

variable {B L W G X : M.obj} {k n : N M}

def matchAt (M : Model.{u}) (L G X : M.obj) (x : Real M) (j : N M) :=
  ∀ t, t < val M L j → bit x (ix M G j t) = bit (IU222FO.row M X j.v) t

def testAt (M : Model.{u}) (B L G X : M.obj) (n : N M) (x : Real M) :=
  ∃ j, live M B L G n j ∧ matchAt M L G X x j

theorem testD (B L G X : M.obj) : ChoiceDef M (testAt M B L G X) := by
  intro Γ A i x a u
  unfold testAt live matchAt ix IU222FO.row
  repeat' first | with_reducible apply bitD | fu1
  exact u.up.up

theorem test_local (B L G X : M.obj) (n : N M) : Local n (testAt M B L G X n) := by
  rintro x y e ⟨j,h,f⟩
  exact ⟨j,h,fun t ht => (e _ (h.2.2 _ ht)).symm.trans (f t ht)⟩

theorem wbit (W : M.obj) (i t : N M) :
    bit (IU222FO.row M W i.v) t = 1 ↔ M.mem t.v (read M W i.v) := by
  rw [IU222FO.row,view,
    (graph_exists (t:=fun j : N M => if M.mem j.v (read M W i.v) then (1:N M) else 0)
      (by fu)).bit_tape]
  split <;> simp_all [Ne.symm nz]

def code (M : Model.{u}) (L W H : M.obj) (k j : N M) (x y : Real M) :=
  tape fun t => if t<k then bit y t else if t<val M L j then bit (IU222FO.row M W j.v) t
    else bit x (ix M H j t)

theorem code_bit (L W H : M.obj) (k j : N M) (x y : Real M) (t) :
    bit (code M L W H k j x y) t = if t<k then bit y t else
      if t<val M L j then bit (IU222FO.row M W j.v) t else bit x (ix M H j t) := by
  unfold code
  rw [(graph_exists (t:=fun t => if t<k then bit y t else
    if t<val M L j then bit (IU222FO.row M W j.v) t else bit x (ix M H j t))
    (by unfold IU222FO.row ix; jl)).bit_tape]
  split
  · exact bit_bool _ _
  split <;> exact bit_bool _ _

theorem code_injective (b : Budget M B L W k) {H : M.obj} {j l : N M}
    (a : live M B L G n j) (c : live M B L G n l)
    (p : (∀ i, i < val M L j → ix M H j i = ix M G j i) ∧
      ∀ t, t<n → ∃ i, i<n ∧ ix M H j i=t)
    {s t r v : Real M} (u : matchAt M L G X s j) (w : matchAt M L G X t l)
    (e : Agree (code M L W H k j s r) (code M L W H k l t v) n) :
    Agree s t n ∧ Agree r v k := by
  have same (i) (z : i<val M L j) (y : i<val M L l) :
      M.mem i.v (read M W j.v) ↔ M.mem i.v (read M W l.v) := by
    rcases split_lt i k with h|h
    · exact iff_of_false ((b.1 _ a.1).2 _ h) ((b.1 _ c.1).2 _ h)
    have r := e i (tll z a.2.1)
    rw [code_bit,code_bit,ite_eq_right (nlt h),ite_eq_right (nlt h),
      ite_eq_left z,ite_eq_left y] at r
    rw [← wbit,← wbit,r]
  have eq : j=l := by
    rcases total j l with (h|h)|h
    · exact h
    · obtain ⟨i,z,y,f⟩ := b.2 _ _ a.1 c.1 h
      exact (f (same i z y)).elim
    obtain ⟨i,y,z,f⟩ := b.2 _ _ c.1 a.1 h
    exact (f (same i z y).symm).elim
  subst l
  constructor
  · intro i hi
    obtain ⟨d,h,rfl⟩ := p.2 i hi
    rcases split_lt d (val M L j) with l|l
    · rw [p.1 d l,u d l,w d l]
    have q := e d h
    have r := nlt (ll (b.1 _ a.1).1 l)
    rwa [code_bit,code_bit,ite_eq_right r,ite_eq_right r,
      ite_eq_right (nlt l),ite_eq_right (nlt l)] at q
  intro i hi
  have q := e i (tll hi (ll (b.1 _ a.1).1 a.2.1))
  rwa [code_bit,code_bit,ite_eq_left hi,ite_eq_left hi] at q

theorem test_charge (b : Budget M B L W k) (u : distinct M B L G)
    (X : M.obj) (n : N M) :
    stretch (size (testAt M B L G X n) n) k ≤ pow n := by
  obtain ⟨H,p⟩ := shuffle_sites u n
  let T := testAt M B L G X n
  have tr : Region M T := fun x => testD _ _ _ _ (Num.const _) x
  let R := fun w j => live M B L G n j ∧ matchAt M L G X (unword w) j
  have dr : SeqDef M R := by
    intro Γ A i j a t
    unfold R live matchAt ix IU222FO.row
    repeat' first | with_reducible apply unwordD | with_reducible apply bitD | fu1
  let m := fun w => minim (R w)
  have mi : Inside m := graph_exists (minD (P:=fun v => R (asN M v))
    (dr (Num.norm (V.root _)).up (Num.norm (V.last _))))
  have get (w) (h : slice T n w) : R w (m w) :=
    (min_spec (SeqDef.row dr w) (at_word h (test_local _ _ _ _ _))).1
  let f := fun w => Cyl (code M L W H k (m (lo w)) (unword (lo w)) (unword (hi w))) n
  have fin : Inside f := by
    apply graph_exists
    let w := Num.norm (V.root M)
    let t := (FnV.fixed mi).call w.lo
    apply cylD _ (Num.const _)
    apply FnV.tape
    let i := Num.norm (V.last (base M))
    exact Num.cond (i.lt (Num.const _)) (bitD (unwordD w.hi.up) i)
      (Num.cond (i.lt (Num.val (V.const L) t.up))
        (bitD (RV.view ((V.const W).rd t.up.v)) i)
        (bitD (unwordD w.lo.up) (Num.val (V.const H) (t.up.cp i))))
  apply (copy_count (slice_local tr n) (size_card tr n) k).le (level_count _) fin
  · exact fun _ _ => ⟨_,rfl⟩
  rintro _ _ ⟨s,r,rfl,hs,hr⟩ ⟨t,v,rfl,ht,hv⟩ e
  simp only [f,lo_cp,hi_cp] at e
  have a := get _ hs
  have c := get _ ht
  obtain ⟨x,y⟩ := code_injective b a.1 c.1 (p _ a.1) a.2 c.2 (cyl_agree e)
  rw [lev_agree (hitLevel hs) (hitLevel ht) x,lev_agree hr hv y]

theorem of_budget (b : Budget M B L W k) (u : distinct M B L G) (X : M.obj) :
    Thin (fun x => ∃ j : N M, M.mem j.v B ∧ matchAt M L G X x j) k := by
  apply (increasing_thin (testD B L G X) (test_local _ _ _ _)
    (fun _ _ l _ ⟨j,a,v⟩ => ⟨j,⟨a.1,ll a.2.1 l,fun t ht => tll (a.2.2 t ht) l⟩,v⟩)
    k (test_charge b u X)).sub
  rintro x ⟨j,h,q⟩
  obtain ⟨m,t⟩ := finite_bound (f:=ix M G j)
    (graph_exists (by unfold ix; fu)) (val M L j)
  exact ⟨plus (val M L j) (S m),j,⟨h,leP _ _,fun i l =>
    tll (ltS.mpr (t _ l)) (leQ _ _)⟩,q⟩

theorem pull_cover (h : Numbered M I e) {P : M.obj → Prop}
    (c : Cover M I P k) : Thin (fun x => P (sample I e x)) k := by
  obtain ⟨B,L,W,A,T,X,b,s,q⟩ := c
  obtain ⟨g,z⟩ := graph_exists (t:=fun i => cp (serial M e (read M A i.v)) (val M T i))
    (by unfold serial; fu)
  have a : distinct M B L g := by
    intro j hj i t hi ht v
    unfold ix at v
    rw [z.fun_eq] at v
    obtain ⟨x,y⟩ := site_inj h ((s _ hj).1 i hi) ((s _ hj).1 t ht) v
    exact (s _ hj).2 i t hi ht x y
  apply (of_budget b a X).sub
  intro x hx
  obtain ⟨j,hj,v⟩ := q _ (sample_rows _ _ _) hx
  refine ⟨j,hj,fun t ht => ?_⟩
  rw [ix,z.fun_eq]
  have r := v t ht
  rwa [sample_bit ((s _ hj).1 _ ht)] at r

end IU222FO.Dyadic
