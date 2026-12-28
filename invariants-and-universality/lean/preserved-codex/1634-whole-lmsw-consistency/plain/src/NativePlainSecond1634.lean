import NativeGridMask1634

/-! Amalgamate the normalized conditions and conclude that the same
ground ordinal omega-two remains a cardinal in the full plain quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}


theorem inner_merge (hp : D.plain.valid p) (hq : D.plain.valid q)
    (m : Grid V p q) (n : Shared V p q) :
    let z := V.ordered (join V (dom V p) (dom V q)) (join V (pts V p) (pts V q))
    Refines (Inner v) z (lower V p) ∧ Refines (Inner v) z (lower V q) := by
  have i : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩
  have a := (pieces hp).inner
  have b := (pieces hq).inner
  have x := row_data i V.laws.omegaOne_spec a
  have y := row_data i V.laws.omegaOne_spec b
  have s := valid_row i V.laws.omegaOne_spec (x.join i y)
  refine ⟨⟨s,a,_,_,_,_,rfl,row_eq a,inner_locks hq m n⟩,s,b,_,_,_,_,rfl,row_eq b,?_⟩
  have comm (x y) : join V x y = join V y x := by
    apply V.laws.ext
    intro z
    rw [join_iff,join_iff,or_comm]
  rw [comm (dom V p),comm (pts V p)]
  exact inner_locks hp m.symm n.symm

theorem merge (hp : D.plain.valid p) (hq : D.plain.valid q)
    (c : Compatible D.few (lead V p) (lead V q))
    (d : Refines (Outer v) (upper V p) (upper V q)) (m : Grid V p q) (n : Shared V p q) :
    Compatible D.plain p q := by
  obtain ⟨t,l,r⟩ := c
  obtain ⟨f,g⟩ := inner_merge hp hq m n
  have s : V.sub (join V (pts V p) (pts V q)) (allPts V p) := by
    intro x hx
    rcases (join_iff _ _ _ _).mp hx with u|u
    · exact (pieces hp).incl _ u
    exact (row_le d).2.1 _ ((pieces hq).incl _ u)
  exact ⟨_,build_le hp l (self d.1) f (by rw [π₁_pair]; exact s),
           build_le hq r d g (by rw [π₁_pair]; exact s)⟩

theorem plain_layer (D : Orders v) : Nonempty (Layer D.plain (Outer v)) := by
  obtain ⟨a,u⟩ := mask_cohen V D.grid
  let t : Mask V V.omega (Safe D) := a.pull (fieldDF V false) (fun _ h => (pieces h.1).first)
  obtain ⟨b,g⟩ := cell_mask D
  obtain ⟨c,w⟩ := pair_mask D
  have i : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩
  obtain ⟨d,z⟩ := Mask.together i t b
  obtain ⟨m,r⟩ := Mask.together i d c
  refine ⟨⟨upper V,argDF V,fun _ h => (pieces h).outer,fun _ _ h => (pieces_le h).2.1,
    fun _ _ h j => above h j,Normal V,?_,fun _ h => normalize h,m,?_⟩⟩
  · intro Z C p x y a _ _
    exact DP.sub (domDF V a) (fieldDF V false (argDF V a))
  intro p q hp hq np nq comp fit
  obtain ⟨df,cf⟩ := r _ _ fit
  obtain ⟨tf,bf⟩ := z _ _ df
  have leadOk := u _ _ (pieces hp).first (pieces hq).first tf
  have grid := g _ _ ⟨hp,np⟩ ⟨hq,nq⟩ bf
  have locks := w _ _ ⟨hp,np⟩ ⟨hq,nq⟩ comp cf
  rcases comp with l|l
  · exact merge hp hq leadOk l grid locks
  exact (merge hq hp leadOk.symm l grid.symm locks.symm).symm

theorem plain_second (a : D.Choices) :
    (carrier D.ground_codes.plain a.minimal.full (V.ordered V.empty (base V))).Card
      (inc a.minimal.full (V.ordered V.empty (base V)) V.omegaTwo) := by
  obtain ⟨l⟩ := plain_layer D
  exact l.second v _ (row_coded _ _ _ _) (outer_closed v) _ a.top₀

theorem plain_scale (a : D.Choices) :
    CorrectScale D.ground_codes.plain a.minimal.full (V.ordered V.empty (base V)) v := by
  apply scale_correct _ _ a.top₀
  rintro x ⟨m,rfl|l⟩
  · exact (world _ _ a.top₀).natural
  rcases V.laws.omegaOne_spec.2.2 _ m l with rfl|y
  · exact plain_one a
  rcases V.laws.omegaTwo_spec.2.2 _ m y with rfl|z
  · exact plain_second a
  exact chain_preserves _ _ a.top₀ (plain_chain D).2 (inf_two V) m z

theorem plain_continuum (a : D.Choices) :
    let W := carrier D.ground_codes.plain a.minimal.full (V.ordered V.empty (base V))
    W.Equinum (W.power W.omega) W.omegaTwo := by
  have h := (plain_scale a).1
  let E := model _ _ _ h
  have i := inf_two V
  exact antisymm (M:=E) (product_upper D.ground_codes.locks D.ground_codes.reals _
    (reverseBox _ _) (block_closed v) (real_ccc D).2 (base_top v) (inf_one V) i v.second
    (grid_size i (product_low D.small i (V.refl_bound _) (sub_bound (inf_sub i)))) _ a.top₀ h)
    (left_lower D.small a.minimal _ a.top₀ h)

end Lock
end
end IU1634.Native
