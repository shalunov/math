import IU882CoinCore
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}

variable {F : N M → Real M → Prop}

theorem stage_code (d : ChoiceDef M F) (l : ∀ n, IU821FO.Local n (F n))
    (e : ∀ {i j}, i ≤ j → ∀ x, F i x → F j x) :
    ∃ U : Real M, ∀ j n x, stage U j n x ↔ F n x := by
  let w := (Num.norm (V.root M)).hi
  obtain ⟨U,u⟩ := mark_set (M:=M) (fun _ v => F (lo v) (unword v))
    (d w.lo (unwordD w))
  refine ⟨U,fun j n x => ⟨?_,?_⟩⟩
  · rintro ⟨v,h,t,a⟩
    exact e h _ (l _ _ _ ((unword_cyl v).same a) ((u _ _).mp t))
  · intro t
    refine ⟨Cyl x n,?_,(u _ _).mpr ?_,own x n⟩
    · rw [Cyl,lo_tab]; exact refl _
    rw [show lo (Cyl x n) = n from lo_tab _ _]
    exact l n _ _ (agreeCyl (unword_cyl _)) t

theorem thin_stages (d : ChoiceDef M F) (l : ∀ n, IU821FO.Local n (F n))
    (e : ∀ {i j}, i ≤ j → ∀ x, F i x → F j x)
    (h : ∀ n, stretch (size (F n) n) k ≤ pow n)
    (cover : ∀ x, P x → ∃ n, F n x) : Thin P k := by
  obtain ⟨U,u⟩ := stage_code d l e
  refine ⟨U,(bound_iff _ _).mpr (fun n => ?_),fun x a => ?_⟩
  · change stretch (size (stage U k n) n) k ≤ pow n
    rw [show stage U k n = F n from funext fun x => propext (u k n x)]
    exact h n
  obtain ⟨n,v⟩ := cover _ a
  exact stage_open _ ((u _ _ _).mpr v)

theorem ev_mono (h : m ≤ n) : ev m ≤ ev n := sum_mono h h

theorem even_agree (h : Agree x y (ev n)) : Agree (evenPart x) (evenPart y) n ∧
    Agree (oddPart x) (oddPart y) n := by
  rw [← interleave_split x,← interleave_split y] at h
  exact ⟨fun j e => (join_spec _ _ j).1.symm.trans
    ((h _ (IU823FO.trans (next _) (evlt e))).trans (join_spec _ _ j).1),
    fun j e => (join_spec _ _ j).2.symm.trans ((h _ (evlt e)).trans (join_spec _ _ j).2)⟩

theorem pair_agree {u v : Real M} (p : Agree x u n) (q : Agree y v n) :
    Agree (join x y) (join u v) (ev n) := by
  intro i l
  rcases parity i with ⟨a,rfl|rfl⟩
  · have e := (split_lt a n).resolve_right (fun b => nlt (ev_mono b) l)
    exact (join_spec _ _ _).1.trans ((p _ e).trans (join_spec _ _ _).1.symm)
  · have e := (split_lt a n).resolve_right (fun b => nlt (ev_mono b) (IU823FO.trans (next _) l))
    exact (join_spec _ _ _).2.trans ((q _ e).trans (join_spec _ _ _).2.symm)

theorem pow_add (n j : N M) : pow (plus n j) = stretch (pow n) j := stretch_assoc 1 _ _

theorem scaled_down {v : N M} (l : m ≤ n) (r : Region M P) (a : IU821FO.Local m P)
    (b : stretch (size P n) v ≤ pow n) : stretch (size P m) v ≤ pow m := by
  obtain ⟨t,rfl⟩ := apart l
  rw [size_scale r a,stretch_swap,pow_add] at b
  exact cancel_stretch b

end IU882.Coin
