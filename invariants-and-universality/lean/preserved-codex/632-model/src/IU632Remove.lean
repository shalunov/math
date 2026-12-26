import IU632Rank
import IU632Double

/-! Removing a Cantor image from the ordinal summand. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

/-- The inverse of an internal bijection, with empty-set default on the
complement of its range. -/
private theorem inverse_rule {A B : M.obj} (h : Equinumerous M A B) :
    ∃ F : M.obj → M.obj, V (base M) F ∧
      (∀ x, M.mem x B → M.mem (F x) A) ∧
      (∀ x, ¬ M.mem x B → F x = M.empty) ∧
      (∀ x y, M.mem x B → M.mem y B → F x = F y → x = y) ∧
      ∀ y, M.mem y A → ∃ x, M.mem x B ∧ F x = y := by
  obtain ⟨f,hf,hu⟩ := h
  let R := fun x y => M.mem x B ∧ M.mem y A ∧ M.mem (M.ordered y x) f
  let F := fun x => pick M.empty (R x)
  have d : V (base M) F := by
    apply V.pick (r:=R) (V.const _)
    unfold R
    fo
  have spec (x) (hx : M.mem x B) : M.mem (F x) A ∧ app M.mem f (F x) x := by
    obtain ⟨y,⟨hy,hyx⟩,uniq⟩ := hu x hx
    have e : F x = y := by
      apply pick_spec (p:=R x) ⟨hx,hy,(app_iff M _ _ _).mp hyx⟩
      exact fun z hz => uniq z ⟨hz.2.1,(app_iff M _ _ _).mpr hz.2.2⟩
    rw [e]
    exact ⟨hy,hyx⟩
  refine ⟨F,d,fun x hx => (spec x hx).1,?_,?_,?_⟩
  · intro x hx
    exact ((pick_iff M.empty (R x) M.empty).mpr
      (.inr ⟨rfl,fun ⟨_,h,_⟩ => hx h.1⟩)).symm
  · intro x y hx hy e
    have ex := read_spec hf (spec x hx).2
    rw [e] at ex
    exact ex.symm.trans (read_spec hf (spec y hy).2)
  · intro y hy
    obtain ⟨x,⟨hx,hyx⟩,_⟩ := hf.2 y hy
    exact ⟨x,hx,(hu x hx).unique (spec x hx) ⟨hy,hyx⟩⟩

/-- Send the two pieces to their separate tags via the inverse enumerations. -/
private theorem partition_embeds {κ L B α β : M.obj} (hl : Equinumerous M α L)
    (hr : Equinumerous M β B) (hb : ∀ x, M.mem x B ↔ M.mem x κ ∧ ¬ M.mem x L) :
    Embeds M κ (tagged M α β) := by
  obtain ⟨f,df,mf,_,injf,_⟩ := inverse_rule hl
  obtain ⟨g,dg,mg,_,injg,_⟩ := inverse_rule hr
  let F := fun x => if M.mem x L then leftTag M (f x) else rightTag M (g x)
  have d : V (base M) F := V.ite ((V.root M).mem (V.const L))
    ((V.const M.empty).ord df) ((V.const M.one).ord dg)
  apply Double.embed d
  · intro x hx
    apply (mem_tagged M _ _ _).mpr
    by_cases t : M.mem x L
    · exact .inl ⟨f x,mf x t,ite_eq_left t⟩
    · exact .inr ⟨g x,mg x ((hb x).mpr ⟨hx,t⟩),ite_eq_right t⟩
  · intro x y hx hy e
    unfold F at e
    split at e <;> rename_i hxl <;> split at e <;> rename_i hyl
    · exact injf x y hxl hyl (op_inj (M:=M) e).2
    · exact (tags_ne M _ _ e).elim
    · exact (tags_ne M _ _ e.symm).elim
    · exact injg x y ((hb x).mpr ⟨hx,hxl⟩) ((hb y).mpr ⟨hy,hyl⟩) (op_inj (M:=M) e).2

theorem complement_full {κ θ L B : M.obj} (hk : InfiniteInitial M κ)
    (ht : IsTheta M θ) (hle : θ = κ ∨ M.mem θ κ) (hs : sub M.mem L κ)
    (hL : L = M.empty ∨ Onto (M:=M) (cantor M) (fun a => M.mem a L))
    (hb : ∀ x, M.mem x B ↔ M.mem x κ ∧ ¬ M.mem x L) :
    full M.mem B κ := by
  have subB : sub M.mem B κ := fun x hx => ((hb x).mp hx).1
  obtain ⟨α,ha,hl⟩ := theta_small hk.1 ht hle hs hL
  have haκ : M.mem α κ := hle.elim (fun e => e ▸ ha) (fun h => hk.1.1 θ h α ha)
  obtain ⟨β,hβ,hr⟩ := ordertype hk.1 subB
  rcases hβ with rfl|hβ
  · exact ⟨subB,hr⟩
  · exact (no_double hk haκ hβ (partition_embeds hl hr hb)).elim

/-- One graph on κ, fixed before choosing the full set of test coordinates. -/
theorem postcompose_default {κ B : M.obj} (hz : M.mem M.empty κ) (h : full M.mem B κ) :
    ∃ f, graph M.mem f (fun x => M.mem x κ) (fun x => M.mem x κ) ∧
      (∀ x, M.mem x κ → ¬ M.mem x B → read M f x = M.empty) ∧
      ∀ y, M.mem y κ → ∃ x, M.mem x B ∧ app M.mem f x y := by
  obtain ⟨F,d,mem,off,_,onto⟩ := inverse_rule (M:=M) (A:=κ) (B:=B) h.2
  have typed (x) : M.mem (F x) κ := by
    by_cases hx : M.mem x B
    · exact mem x hx
    · rwa [off x hx]
  obtain ⟨f,hf,he⟩ := graph_exists_on (M:=M) κ (B:=fun x => M.mem x κ) d (fun x _ => typed x)
  refine ⟨f,hf,fun x hx hn => (read_spec hf (he x hx)).trans (off x hn),fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := onto y hy
  exact ⟨x,hx,he x (h.1 x hx)⟩

theorem postcompose {κ B : M.obj} (hz : M.mem M.empty κ) (h : full M.mem B κ) :
    ∃ f, graph M.mem f (fun x => M.mem x κ) (fun x => M.mem x κ) ∧
      ∀ y, M.mem y κ → ∃ x, M.mem x B ∧ app M.mem f x y := by
  obtain ⟨f,hf,_,hit⟩ := postcompose_default hz h
  exact ⟨f,hf,hit⟩

end
end InvariantsUniversality.Chapter6.InternalJ
