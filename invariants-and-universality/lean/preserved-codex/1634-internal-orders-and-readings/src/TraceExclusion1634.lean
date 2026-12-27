import ActualTopology1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative

variable {P R : InternalForcing M} {V f r s t z w n m c : ZFSet.{u}}
    {G : Set R.Conditions}

theorem literal_false {x y i j a b : ZFSet.{u}} (ha : a ∈ digits) (hb : b ∈ digits)
    (h : Lit omega digits ∅ one x y (tuple i j a)) (ne : b ≠ a)
    (u : i = ∅ → (j ∈ x ↔ b = one)) (v : i = one → (j ∈ y ↔ b = one)) : False := by
  have uniq (k : a = one ↔ b = one) : False := by
    rcases mem_pair.mp ha with e|e
    · rcases mem_pair.mp hb with d|d
      · exact ne (d.trans e.symm)
      exact zero_ne_one (e.symm.trans (k.mpr d))
    exact ne ((k.mp e).trans e.symm)
  obtain ⟨j',_,d,_,l|l⟩ := h
  · obtain ⟨e,q⟩ := pair_inj.mp l.1
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact uniq (l.2.symm.trans (u e))
  obtain ⟨e,q⟩ := pair_inj.mp l.1
  obtain ⟨rfl,rfl⟩ := pair_inj.mp q
  exact uniq (l.2.symm.trans (v e))

theorem avoid_miss {x y B T : ZFSet.{u}} (hc : c ∈ cyls M)
    (hf : IsFunc (prod V omega) digits T) (rx : RealRow T s x) (ry : RealRow T t y)
    (sub : B ⊆ T) (avoid : Avoid M ∅ one B (pair s t) c) :
    ¬ Hit omega digits ∅ one c x y := by
  intro hit
  obtain ⟨i,_,j,_,a,_,e,u,_,⟨v,_,h⟩,b,_,ne,l⟩ := avoid
  obtain ⟨hj,ha⟩ := pair_mem_prod.mp (pair_mem_prod.mp ((fin_mem.mp hc).1 e)).2
  have hb := (pair_mem_prod.mp (hf.1 (sub l))).2
  have val (k r) (eq : k = u) (row : RealRow T k r) : j ∈ r ↔ b = one := by
    subst k
    rw [row _ hj]
    exact ⟨func_single hf (sub l),fun g => g ▸ sub l⟩
  apply literal_false ha hb (hit _ e) ne
  · intro ei
    rcases h with a|a
    · exact val _ _ (pair_inj.mp a.2).1 rx
    exact (zero_ne_one (ei.symm.trans a.1)).elim
  intro ei
  rcases h with a|a
  · exact (zero_ne_one (a.1.symm.trans ei)).elim
  exact val _ _ (pair_inj.mp a.2).2 ry

theorem excluded (U : Space M) (h : IsPair P V f r R)
    (d : BitRead R V z) (e : Weights R w) (g : Generic R G)
    {x y p b i j} {a : R.Conditions} (ha : a ∈ G) (k : Entry P V f r a.val p b i j)
    (neg : tuple n m (pair s t) ∈ j) (rx : RealRow (val R G z) s x)
    (ry : RealRow (val R G z) t y) :
    TruthBit (extension R G) (val R G w) n x y := by
  have mm := (pair_mem_prod.mp (pair_mem_prod.mp ((fin_mem.mp k.neg).1 neg)).2).1
  refine ⟨m,mm,?_⟩
  rintro ⟨c,_,cw,hit⟩
  obtain ⟨a',ha',_,_,_,_,k',pos⟩ := (weight_read U h e g).mp cw
  obtain ⟨a'',ha'',l,l'⟩ := g.directed ha ha'
  obtain ⟨p'',b'',i'',j'',k''⟩ := h.entry a''
  have t' := (instructions_mono h l k k'').2 neg
  have c' := (instructions_mono h l' k' k'').1 pos
  have hc := (pair_mem_prod.mp (pair_mem_prod.mp ((fin_mem.mp k''.pos).1 c')).2).2
  have inM := U.down (fin_mem.mp k''.pos).2.1 c'
  have outM := U.down (fin_mem.mp k''.neg).2.1 t'
  have snd {a b : ZFSet.{u}} (ab : pair a b ∈ M) : b ∈ M :=
    U.down (U.down ab (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl))
  have fst {a b : ZFSet.{u}} (ab : pair a b ∈ M) : a ∈ M :=
    U.down (U.down ab (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inl rfl))
  have av := k''.apart _ (fst inM) _ (fst (snd inM)) _ (snd (snd outM)) _ (snd (snd inM)) t' c'
  have rd := d.2.2.2 g
  exact avoid_miss hc rd.2.1 rx ry
    (fun _ t => (rd.2.2 _).mpr ⟨a'',ha'',b'',k''.read U,t⟩) av hit


end IU1634.Internal
