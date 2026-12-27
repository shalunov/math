import IU873ZeroOne
/-! The two actual internal ultrafilters and their finite-change laws. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

theorem tail_reduce (a b : Real M) (n : N M) (e : ∀ i, n ≤ i → bit a i = bit b i) :
    TLe a b := by
  let w := tab n (bit a)
  open Computes in
    apply (ident.iflt (kon n) ((kon w).look ident) (Computes.self (bitIn b))).cong
  intro i
  split
  next l => exact look_tab (bitIn a) l
  next l => exact (e _ ((total _ _).resolve_right l)).symm

theorem joined_equal (z a b : Real M) (n : N M)
    (e : ∀ i, n ≤ i → bit a i = bit b i) :
    degree (join z a) = degree (join z b) := by
  apply (degree_eq _ _).mpr
  exact ⟨join_le (join_l _ _) ((tail_reduce a b n e).trans (join_r _ _)),
    join_le (join_l _ _) ((tail_reduce b a n (fun _ l => (e _ l).symm)).trans (join_r _ _))⟩

theorem vector_stable (I a : M.obj) (z w : Real M) (n : N M)
    (e : ∀ i, n ≤ i → bit z i = bit w i) : vector M I a z = vector M I a w := by
  apply maps_ext (vector_maps _ _ _) (vector_maps _ _ _)
  intro j h
  rw [vector_get a z h,vector_get a w h]
  apply joined_equal _ _ _ n
  intro i l
  rw [row_sample,row_sample,Slots.sample_bit,Slots.sample_bit]
  exact e _ (ll l (cpR _ _))

theorem fair_ultra (ad : AD M) {X U : M.obj} {f : Real M → M.obj}
    (m : ∀ B, M.mem B U ↔ M.sub B X ∧ Fair M (fun z => M.mem (f z) B))
    (g : ∀ z, M.mem (f z) X)
    (d : ∀ B, Region M (fun z => M.mem (f z) B))
    (s : ∀ z w n, (∀ i, n ≤ i → bit z i = bit w i) → f z = f w) : ultra M X U := by
  refine ⟨fun B e => (M.power_spec _ _).mpr ((m B).mp e).1,
    (m _).mpr ⟨fun _ => id,fair_mono (fair_true M) (fun z _ => g z)⟩,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨_,e⟩ := fair_nonempty ((m _).mp h).2
    exact M.empty_spec _ e
  · intro A B t u v
    exact (m _).mpr ⟨v,fair_mono ((m _).mp t).2 fun _ => u _⟩
  · intro A B h v
    have t (x) := mem_cut A ((V.root M).mem (V.const B)) x
    exact (m _).mpr ⟨fun x y => ((m _).mp h).1 x ((t x).mp y).1,
      fair_mono (fair_both ((m _).mp h).2 ((m _).mp v).2) fun _ => (t _).mpr⟩
  intro A t
  rcases zero_one ad (P:=fun z => M.mem (f z) A) (d A) (fun z w ⟨n,e⟩ h => by change M.mem (f w) A; rwa [← s z w n e]) with h|h
  · exact .inl ((m _).mpr ⟨t,h⟩)
  have b (x) := mem_cut X ((V.root M).mem (V.const A)).neg x
  exact .inr ((m _).mpr ⟨fun x y => ((b x).mp y).1,
    fair_mono h fun z e => (b _).mpr ⟨g z,e⟩⟩)

theorem coins_ultra (ad : AD M) (I a : M.obj) : ultra M (vectors M I) (coins M I a) :=
  fair_ultra ad (f:=vector M I a) (mem_coins I a) (vector_in _ _)
    (fun _ {_ _ _} z => (vectorV I a z).mem (V.const _)) (vector_stable I a)

theorem translated_ultra (ad : AD M) (b : Real M) : ultra M (degrees M) (translated b) :=
  fair_ultra ad (f:=fun z => degree (join b z)) (mem_translated b)
    (fun _ => in_degrees _) (fun _ {_ _ _} z =>
      (V.degree (joinV (RV.const b) z)).mem (V.const _)) (joined_equal b)

end IU873
