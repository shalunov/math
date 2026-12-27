import IU13BProjUniversal
import IU13BRankUniform

/-! Tree of all finite last-coordinate words with no coded open hit.
Each branch is an actual internal map on the model's whole omega. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {d R r x y a b n s t p q z X Y P Q : M.obj}
variable {F k W i : M.obj}

def BadTree (M : ZFCModel.{u}) (F d k r x y a z : M.obj) :=
  real M z ∧ ∀ i, M.mem i z ↔
    ∃ q, M.mem q F ∧ M.atPair d q i ∧ ¬ Hit M M.omega k r x y a q

theorem bad_tree (m : M.Map d F M.omega) (k r x y a : M.obj) :
    ∃ z, BadTree M F d k r x y a z := by
  obtain ⟨z,g⟩ := M.cut M.omega
    (push F (push d (push M.omega (push k (push r (push x (push y (M.env a))))))))
    (fun u => ∃ q, M.mem q (u 1) ∧ M.atPair (u 2) q (u 0) ∧
      ¬Hit M (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) q)
    (by repeat first | apply dHit | apply D.atom | apply D.atPair | apply D.neg |
          apply D.both | apply D.some)
  refine ⟨z,(M.laws.power_spec _ _).mpr (fun _ h => ((g _).mp h).1),?_⟩
  intro i
  exact (g _).trans ⟨And.right,fun ⟨q,u,e,l⟩ => ⟨(pair_domain m e).2,q,u,e,l⟩⟩

theorem bad_word_iff (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (tree : BadTree M F d k r x y a z) (e : M.atPair d q i) :
    M.mem i z ↔ ¬Hit M M.omega k r x y a q := by
  rw [tree.2]
  constructor
  · rintro ⟨v,hv,o,h⟩
    obtain rfl := inj _ _ hv (pair_domain m e).1 ((map_at m o).trans (map_at m e).symm)
    exact h
  exact fun h => ⟨q,(pair_domain m e).1,e,h⟩

theorem hit_last_mono (u : M.sub q b) (h : Hit M M.omega k r x y a q) :
    Hit M M.omega k r x y a b := by
  obtain ⟨n,s,t,p,v,w,j,m,⟨hs,ht,hp,hv⟩,e,l⟩ := h
  exact ⟨n,s,t,p,v,w,j,m,⟨hs,ht,hp,fun _ n' => u _ (hv _ n')⟩,e,l⟩

theorem bad_tree_valid (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (tree : BadTree M F d k r x y a z) : valid M F d z := by
  intro s t i j _ _ sub hs ht b'
  exact (bad_word_iff m inj tree hs).mpr (fun h =>
    (bad_word_iff m inj tree ht).mp b' (hit_last_mono sub h))

theorem bad_tree_exists (m : M.Map d F M.omega) (inj : M.InjOn d F) (k r x y a : M.obj) :
    ∃ z, BadTree M F d k r x y a z ∧ valid M F d z := by
  obtain ⟨z,h⟩ := bad_tree m k r x y a
  exact ⟨z,h,bad_tree_valid m inj h⟩

theorem bad_follows_iff (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (tree : BadTree M F d k r x y a z) (mb : M.Map b M.omega M.omega) :
    followsTree M M.omega d z b ↔ ¬Hit M M.omega k r x y a b := by
  constructor
  · rintro h ⟨n,s,t,p,q,v,j,u,⟨hs,ht,hp,hq⟩,e,l⟩
    obtain ⟨q',i,mq',h',i',z'⟩ := h n u.1
    obtain rfl := prefix_unique mb mb u.2.2.2.2.1 mq' hq h' (fun _ _ => rfl)
    exact (bad_word_iff m inj tree i').mp z'
      ⟨n,s,t,p,_,v,j,u,⟨hs,ht,hp,fun _ t' => t'⟩,e,l⟩
  intro h n hn
  obtain ⟨q,mq,sub⟩ := restrict_map mb (M.omega_ord.1 _ hn)
  have i' := (m.2 _ ((w _).mpr ⟨n,hn,mq⟩)).2
  exact ⟨q,_,mq,sub,i',(bad_word_iff m inj tree i').mpr (fun t' => h (hit_last_mono sub t'))⟩

theorem bad_branch_iff (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (tree : BadTree M F d k r x y a z) :
    branch M M.omega d z ↔ ∃ b, M.Map b M.omega M.omega ∧ ¬Hit M M.omega k r x y a b :=
  exists_congr fun _ => and_congr_right fun mb => bad_follows_iff w m inj tree mb

theorem bad_wf_iff (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (tree : BadTree M F d k r x y a z) :
    M.mem z W ↔ ∀ b, M.Map b M.omega M.omega → Hit M M.omega k r x y a b := by
  rw [wf, bad_branch_iff w m inj tree]
  exact ⟨fun h b mb => Classical.byContradiction fun n => h.2.2 ⟨b,mb,n⟩,
    fun h => ⟨tree.1,bad_tree_valid m inj tree,fun ⟨b,mb,n⟩ => n (h b mb)⟩⟩

end IU13B.ModelBT.Wadge.Projective
