import IU885Homogeneous
/-! Cost of a clopen code in any donor fair graph. This direction is used
only to transfer positivity of a closed piece to its finite traces. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.DiagProb IU822Internal.Maximal
open IU822Internal.Fair (Q ratOf)
open IU822Internal (app fairCoin)
variable {x y z B c f μ X i n D A r E Y : M}

theorem donor_sum (a : unitCut x) (b : unitCut y) (m : sumCut x y z)
    {p q t : Price M} (u : ¬code p ∈ₘ x) (v : ¬code q ∈ₘ y) (l : p+q ≤ t) :
    ¬code t ∈ₘ z := by
  intro e
  obtain ⟨i,j,d,s,f,g,w,h,add,lt⟩ := (m _ _ t.frac).mp ((app_code _).mp e)
  let α := ratOf (zf822 M) f
  let β := ratOf (zf822 M) g
  have low {c : M} {v : Price M} (hv : unitCut c) (n : ¬code v ∈ₘ c)
      (r : Price M) (k : IU822Internal.zero r.a.val ∨ app c r.a.val r.b.val) : r ≤ v := by
    rcases k with k|k
    · have eq : r.a = 0 := Num.ext (IU822Internal.zf_zero_unique (zf822 M) k (Num.is_zero _))
      rw [Q.le_iff,eq,MulZeroClass.zero_mul]
      exact (v.a*r.b).nonneg
    exact Q.not_lt.mp (fun t => n (price_down (cut_agree hv) ((app_code r).mpr k) t.le))
  have le := (Q.add_le_add (low a u α w) (low b v β h)).trans l
  have he : s = (α.a + β.a).val := IU822Internal.zf_add_unique (zf822 M) add (α.a.adds β.a)
  subst s
  let o : Price M := ⟨α.a+β.a,α.b,α.pos⟩
  have t' : t < o := (Q.ratio_iff t o).mp lt
  exact (not_lt_of_ge ((Q.add_same α.a β.a α.pos).2.trans le)) t'

theorem donor_cyl (g : BinaryChart c f) (h : fairCoin μ) (k : n ∈ₘ ωₘ)
    (j : r ∈ₘ power ωₘ) (b : IU845.Cylinder (power ωₘ) n r B)
    (v : Image f B X) (e : app μ X x) :
    ¬code (⟨1,card (power n),count_power_pos k⟩ : Price M) ∈ₘ x := by
  obtain ⟨s,t⟩ := g.bij.1.2.1 _ j
  obtain ⟨U,w,z,i,d,u,a,l,p,q,y⟩ := h.2 s n ((g.carrier _).mp (g.bij.1.val t).2) (nat822.mpr k)
  obtain rfl : U = X := ZF.ext fun x => (u x).trans (g.cylinder_image t k b v x).symm
  obtain rfl := measure_unique h.1 a e
  obtain rfl := IU822Internal.zf_zero_unique (zf822 M) l (Num.is_zero (zf822 M))
  have eq : i = (1 : Amount M).val := IU822Internal.zf_succ_unique (zf822 M) p (0 : Amount M).is_next
  have eq' : d = (card (power n)).val :=
    (sizeAt (k_nat _ k).power).mp ⟨nat822.mp q.2.1,power_count q⟩
  subst i d
  let a' : Price M := ⟨1,card (power n),count_power_pos k⟩
  exact fun j => lt_irrefl a' ((below_price a' a').mp (((value_agree y) _).mp j).2)

theorem donor_band (g : BinaryChart c f) (h : fairCoin μ) (k : n ∈ₘ ωₘ)
    (j : Sub D (power n)) (b : Band n D B) (v : Image f B X) (e : app μ X x) :
    ¬code (⟨card D,card (power n),count_power_pos k⟩ : Price M) ∈ₘ x := by
  let d := card (power n)
  have p : 0 < d := count_power_pos k
  let P := fun T => ∀ B X x, Band n T B → Image f B X → edge μ X x →
    ∃ i, SizeAt T i ∧ ¬edge x i d.val
  have kd := Column.k_subset (k_nat _ k).power j
  suffices t : P D by
    obtain ⟨i,s,a⟩ := t _ _ _ b v (app822.mp e)
    obtain rfl := (sizeAt kd).mp s
    exact fun l => a (edge_iff.mpr l)
  refine kfin_ind kd P (by iu884_formula) ?_ ?_
  · intro A U u a w t
    have emp : U = ∅ₘ := by
      apply no_empty
      intro y l
      obtain ⟨r,r',_⟩ := (w _).mp l
      obtain ⟨_,_,x',_⟩ := (a _).mp r'
      exact (zero _ x').elim
    obtain ⟨_,_,_,_,_,⟨_,_,o,_,_,_,z,_,_,r⟩,_⟩ := h.1
    obtain rfl := IU822Internal.zf_zero_unique (zf822 M) z zero
    subst U
    obtain rfl := measure_unique h.1 (app822.mpr t) r
    exact ⟨_,(sizeAt k_empty).mpr rfl,fun q => zero _ (edge_iff.mp q)⟩
  intro E r F s hr add ih
  by_cases u : r ∈ₘ E
  · have eq : F = E := ZF.ext fun _ => (add _).trans (or_iff_left_of_imp (fun l => l.symm ▸ u))
    exact eq.symm ▸ ih
  intro A U z a w t
  obtain ⟨C,c'⟩ := make_band n E
  obtain ⟨H,l⟩ := (IU851.Join.host (model M)).cylinder (power ωₘ) n r
  have r' : r ∈ₘ power ωₘ := power_spec.mpr (sub_trans (power_spec.mp (j _ hr)) (nat_sub _ k))
  obtain ⟨L,_,o⟩ := g.bij.inj.image c'.sub
  obtain ⟨T,_,m⟩ := g.bij.inj.image (show Sub H (power ωₘ) from (cylinder_borel k r' l).1)
  obtain ⟨α,i',_⟩ := h.1.value (g.borel_image (c'.borel k) o)
  obtain ⟨β,j',_⟩ := h.1.value (g.borel_image (cylinder_borel k r' l) m)
  obtain ⟨un,dis⟩ := a.partition c' l (j _ hr) u add
  have dj : ∀ r, r ∈ₘ L → ¬r ∈ₘ T := by
    intro r s q
    obtain ⟨y,g',t'⟩ := (o _).mp s
    exact dis _ g' ((g.bij.inj.read_image m t').mp q)
  obtain ⟨V,y,_,q,v',l'⟩ := two_term (zf822 M) h.1 i' j' dj
  obtain rfl : V = U := ZF.ext fun x => (q x).trans (union_image o m w un x).symm
  obtain rfl := measure_unique h.1 v' (app822.mpr t)
  have ke := Column.k_subset kd s
  obtain ⟨i,a',z'⟩ := ih _ _ _ c' o (app822.mp i')
  obtain rfl := (sizeAt ke).mp a'
  refine ⟨_,(sizeAt (ke.add add)).mpr rfl,fun j => ?_⟩
  have h1 : ¬code (⟨card E,d,p⟩ : Price M) ∈ₘ α := fun w' => z' (edge_iff.mpr w')
  refine donor_sum (t:=⟨card F,d,p⟩) (cut_of_value h.1 i') (cut_of_value h.1 j') l'
    h1 (donor_cyl g h k r' l m j') ?_ (edge_iff.mp j)
  rw [card_add ke add u]
  exact (Q.add_same _ _ p).1

