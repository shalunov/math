import IU13BGmSepGames

/-! Replace the quantifiers over sets in the IF test by quantifiers
over the fixed internally countable family of finite words. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {F d P W I A D R S x y a b e u v i j Q H f z k T C : M.obj}

def pathCheck (M : ZFCModel.{u}) (F d x b : M.obj) :=
  (∃ s t, M.mem s F ∧ M.mem t F ∧ M.app d s = M.app b M.empty ∧
    M.app d t = M.app b M.one ∧ M.sub s t ∧ M.mem (M.app d t) x ∧ ¬M.mem (M.app d s) x) ∨
  (∀ n, M.mem n M.omega → ∃ s, M.mem s F ∧ M.Map s n M.omega ∧ M.sub s b ∧ M.mem (M.app d s) x)

theorem path_iff (w : words M F) (m : M.Map d F M.omega) :
    pathCheck M F d x b ↔ witness M d x b := by
  refine or_congr ?_ (forall_congr' fun n => imp_congr_right fun hn => ?_)
  · constructor
    · rintro ⟨s,t,hs,ht,e,g,c,p,q⟩
      rw [e] at q
      rw [g] at p
      exact ⟨s,t,by rw [←e]; exact (m.2 _ hs).2,by rw [←g]; exact (m.2 _ ht).2,c,p,q⟩
    · rintro ⟨s,t,h,k,c,p,q⟩
      exact ⟨s,t,(pair_domain m h).1,(pair_domain m k).1,map_at m h,map_at m k,c,
        by rw [map_at m k]; exact p,by rw [map_at m h]; exact q⟩
  · exact ⟨fun ⟨s,h,g,p,q⟩ => ⟨s,_,g,p,(m.2 _ h).2,q⟩,
      fun ⟨s,_,h,g,p,q⟩ => ⟨s,(w _).mpr ⟨n,hn,h⟩,h,g,by rw [map_at m p]; exact q⟩⟩

theorem source_iff (w : words M F) (m : M.Map d F M.omega)
    (s : WF M F d W) (c : complement M (M.power M.omega) W I) (r : real M x) :
    M.mem x I ↔ ∃ b, M.Map b M.omega M.omega ∧ pathCheck M F d x b :=
  (c x).trans ((and_iff_right r).trans ((witness_iff m s r).trans
    (exists_congr fun _ => and_congr_right fun _ => (path_iff w m).symm)))

theorem payoff_value (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (r : coded_payoff M P I A R) (hx : real M x) (he : real M e)
    (hu : real M u) (hv : real M v) :
    M.atPair R (M.ordered x e) (M.ordered u v) ↔
      M.sub u e ∧ M.sub v e ∧ winII M M.omega I A x e u v := by
  rw [r.2 _ _ ((z _).mpr ⟨x,e,hx,he,rfl⟩) ((z _).mpr ⟨u,v,hu,hv,rfl⟩)]
  constructor
  · rintro ⟨_,_,_,_,a,b,p⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) b
    exact p
  · exact fun h => ⟨x,e,u,v,rfl,rfl,h⟩

end IU13B.ModelBT.Wadge.Projective
