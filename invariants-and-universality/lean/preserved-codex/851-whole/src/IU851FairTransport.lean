import IU851Halves
import IU862NativeRationalNat
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


theorem num_inj {i j : N M} (e : num i = num j) : i = j := N.ext (congrArg IU845.N.val e)

theorem rat_plus (a b c : N M) (h : c ≠ 0) :
    rat a c h + rat b c h = rat (plus a b) c h := by
  unfold rat
  rw [Localization.add_mk_self,num_add]

theorem dark_value {f : M.obj} (p : ProviderProb M f) (h : SymmetricCyl M (read M f))
    (n : N M) : ∀ a b : N M, b ≠ 0 →
      (M.atPair (read M f (dark n)) a.v b.v ↔ times M a (width n) < b) := by
  have r := original_regular p
  apply D.ind (r:=fun i => ∀ a b : N M, b ≠ 0 →
    (M.atPair (read M f (dark i)) a.v b.v ↔ times M a (width i) < b)) _ _ _ n
  · apply D.allN
    apply D.allN
    have i := Num.norm (V.root M)
    have a := Num.norm (V.last (base M))
    have b := Num.norm (V.last (base M).up)
    exact (b.eq (Num.const 0)).neg.imp
      (((a.v.up.ord b.v).mem ((V.const f).rd (varyDark i).up.up)).iff
        ((IU862.Native.Arithmetic.numTimes a.up (numWidth i.up.up)).lt b))
  · intro a b _
    have e : times M a 1 = a := num_inj (by rw [num_mul,num_one,mul_one])
    rw [dark_zero,r.top,width_zero,e]
    exact (one845 M _).trans (frac_lt a b)
  intro i ih a b hb
  have u := r.good _ (dark_event (S i))
  have w := r.good _ (dark_event i)
  have d := double_iff u (dark_halves r h i) (rat a b hb)
  rw [rat_plus] at d
  have e : times M (plus a a) (width i) = times M a (width (S i)) := by
    apply num_inj
    rw [width_next,num_mul,num_mul,num_add,num_add,mul_add,add_mul]
  exact (u.iff (rat_code _ _ hb)).trans (d.trans ((w.iff (rat_code _ _ hb)).symm.trans
    ((ih _ _ hb).trans (by rw [e]))))

theorem dark_fraction {f : M.obj} (p : ProviderProb M f) (h : SymmetricCyl M (read M f))
    (n : N M) : IU845.FractionValue M.omega (1 : N M).v (width n).v (read M f (dark n)) := by
  have u := (original_regular p).good _ (dark_event n)
  intro t
  by_cases l : IU845.Frac M.omega t
  · obtain ⟨a,b,rfl,s⟩ := frac_parts l
    have e : times M 1 b = b := num_inj (by rw [num_mul,num_one,one_mul])
    have q := rat_lt a b 1 (width n) (nz s) (width_pos n)
    rw [e] at q
    exact (dark_value p h n a b (nz s)).trans ((q.symm.trans
      ((rat_code a b (nz s)).below (num 1) (denom _ (width_pos n))).symm).trans
      (and_iff_right ((frac_lt _ _).mpr s)).symm)
  exact iff_of_false (fun e => l (u.1 t e)) (fun e => l e.1)

theorem fair_of_symmetric {f : M.obj} (p : ProviderProb M f)
    (h : SymmetricCyl M (read M f)) : ProviderCoin M f := by
  refine ⟨p,fun i hi => ?_⟩
  let n : N M := ⟨i,hi⟩
  refine ⟨_,_,_,_,_,M.power_spec i,(width n).ok,width_power n,M.empty_spec,
    succ845 M.empty,dark_fraction p h n,?_⟩
  intro r B _ b
  have t := (cylinder n r B).mp b
  have s : M.sub (meet M r i) n.v := fun x u => ((mem_meet r i x).mp u).2
  have a : Cylinder M n (meet M r i) B := by
    intro x
    apply (t x).trans
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro k
    rw [mem_meet,and_iff_left (show M.mem j.v i from k)]
  have m := (original_table p).get (cyl_event s a)
  rwa [h n _ _ s a] at m

theorem coin_encode {f : M.obj} (p : Fair M f) : ProviderCoin M (recode M f) := by
  apply fair_of_symmetric (prob_encode p.1)
  intro n s A hs a
  have t := Table.retag (show Table M f (read M f) from p.1.graph)
  rw [t.readout (cyl_event hs a),t.readout (dark_event _),p.2 n s _ A _ hs (empty_sub _) a (dark_cyl n)]

theorem coin_decode {f : M.obj} (p : ProviderCoin M f) : Fair M (recode M f) :=
  ⟨prob_decode p.1,symmetry p⟩

theorem tests_transport (Y W : M.obj) :
    Tests M (Fair M) Y W ↔ Tests M (ProviderCoin M) Y W :=
  ⟨tests_mono Y W (fun f p => ⟨_,coin_encode p,(recode_null f).1⟩),
    tests_mono Y W (fun f p => ⟨_,coin_decode p,(recode_null f).1⟩)⟩

end IU851.Join
