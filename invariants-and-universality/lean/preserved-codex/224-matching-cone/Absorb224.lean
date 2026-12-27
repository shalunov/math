import JoinModel224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}
variable {n k l : N M} {A₀ Δ Z : M.obj}
variable {x x' y' w' g : M.obj}

theorem mask_sub (J K : M.obj) : M.sub (diff M J K) J := fun _ h => ((diff_spec _ _ _ _).mp h).1

theorem mask_twice (s : M.sub K J) : diff M J (diff M J K) = K := by
  apply M.ext; intro j; rw [diff_spec,diff_spec]
  exact ⟨fun h => byContradiction fun u => h.2 ⟨h.1,u⟩,fun u => ⟨s _ u,fun w => w.2 u⟩⟩

theorem act_inj (act : Action M J H) (hh : M.mem h H) (hi : M.mem i J) (hj : M.mem j J)
    (e : read M h i = read M h j) : i = j := by
  obtain ⟨l,_,u⟩ := act.inv _ hh
  rw [← (u i hi).2,e,(u j hj).2]

theorem act_marked (act : Action M J H) (s : M.sub K J) (hh : M.mem h H)
    (fix : Pointwise M (diff M J K) h) (hj : M.mem j K) : M.mem (read M h j) K :=
  fixed_moves act s hh fix hj

theorem transfer_join (src : Action M I G) (act : Action M J H)
    (hb : IU222FO.Rows M J b) (p₀ : Preserves M J H b)
    (a₀ : Allocation M I G J H A₀ K Δ)
    (hg : M.mem g G) (hh : M.mem h H) (fix : Pointwise M (diff M J K) h)
    (comm : ∀ i, M.mem i A₀ → read M Δ (read M g i) = read M h (read M Δ i))
    (ex : ∀ i, M.mem i I → read M x' (read M g i) = read M x i)
    (dy : DegreesAt M J y) (dy' : DegreesAt M J y')
    (a : Joins M A₀ K Δ b x y) (a' : Joins M A₀ K Δ b x' y')
    (hj : M.mem j K) : read M y' (read M h j) = read M y j := by
  have s := a₀.2.1
  have w := act_marked act s hh fix hj
  have k := p₀ _ hh _ (s _ hj)
  rw [(valid ((raw.mp hb).1 _ (s _ w))).2,(valid ((raw.mp hb).1 _ (s _ hj))).2] at k
  obtain ⟨l,r⟩ := (degree_eq _ _).mp k
  apply below_ext (dy'.2 _ (s _ w)) (dy.2 _ (s _ hj))
  intro z
  rw [a' _ w,a _ hj]
  have inv := a₀.2.2.2.2.1 _ hg
  constructor
  · rintro ⟨b₀,f₀⟩
    refine ⟨r.trans b₀,fun i hi e => ?_⟩
    rw [← ex i (a₀.1 _ hi)]
    exact f₀ _ ((inv i (a₀.1 _ hi)).mp hi) (by rw [comm i hi,e])
  rintro ⟨b₀,f₀⟩
  refine ⟨l.trans b₀,fun i hi e => ?_⟩
  obtain ⟨u,hu,t⟩ := src.inv _ hg
  have ok := (src.maps _ hu).1 _ (a₀.1 _ hi)
  have v := (t i (a₀.1 _ hi)).1
  have u₀ := (inv _ ok).mpr (by rw [v]; exact hi)
  have e₀ := comm _ u₀
  rw [v,e] at e₀
  have j₀ := s _ (a₀.2.2.1.1 _ u₀)
  have t₀ := ex _ ok
  rw [v] at t₀
  rw [t₀]; exact f₀ _ u₀ (act_inj act hh j₀ (s _ hj) e₀.symm)

theorem absorbs (src : Action M I G) (act : Action M J H)
    (hb : IU222FO.Rows M J b) (p₀ : Preserves M J H b)
    (a₀ : Allocation M I G J H A₀ K Δ) (ex : IU224.same M I G x x')
    (ew : IU224.same M (diff M J K) (induced M J H (diff M J K)) w w')
    (dy : DegreesAt M J y) (dy' : DegreesAt M J y')
    (a : Joins M A₀ K Δ b x y) (a' : Joins M A₀ K Δ b x' y')
    (l : ∀ j, M.mem j (diff M J K) → read M y j = read M w j)
    (l' : ∀ j, M.mem j (diff M J K) → read M y' j = read M w' j) :
    IU224.orbit M J H y = IU224.orbit M J H y' := by
  obtain ⟨g,hg,e⟩ := ex
  obtain ⟨h,hh,f₀,k⟩ := a₀.2.2.2.2.2 _ hg
  obtain ⟨u,hu,v⟩ := ew
  obtain ⟨d,hd,r,rfl⟩ := (induced_mem act (mask_sub _ _) _).mp hu
  obtain ⟨o,ho,z⟩ := act.mul _ _ hh hd
  apply (IU224.orbit_eq act (degMap.mp dy')).mpr
  refine ⟨o,ho,fun j hj => ?_⟩
  rw [z j hj]
  by_cases m : M.mem j K
  · rw [mask_twice a₀.2.1] at r
    rw [r _ (fixed_moves act a₀.2.1 hh f₀ m)]
    exact transfer_join src act hb p₀ a₀ hg hh f₀ k e dy dy' a a' m
  have u := (diff_spec M J K j).mpr ⟨hj,m⟩
  have v₀ := v j u
  rw [rest_read _ u] at v₀
  rw [f₀ j u,l' _ (fixed_moves act (mask_sub _ _) hd r u),v₀,l _ u]

end Joined224
