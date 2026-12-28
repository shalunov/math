import IU13BNativeMSOriginalLegalStage
import IU13BNativeMSPreparedKeyMap
import IU13BNativeMSLegalCandidateBank

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_active_candidate_legal_original_bank
    {κ π H l r QBase Keys Y N CY CN P Y₀ N₀ A₀ B₀ C F I D V W VC : M.obj}
    (ok : M.Ordinal κ) (wk : M.mem M.omega κ)
    (hm : M.Map H M.omega M.omega)
    (eligible : ∀ s, M.mem s QBase ↔ WeakKeyEligible M H s M.omega)
    (ym : M.Map Y QBase CY) (nm : M.Map N QBase CN)
    (prepared : ∀ s, M.mem s QBase →
      PreparedRawKey M H s (M.app P s) ∧
      M.app Y s = M.app Y₀ (M.app P s) ∧ M.app N s = M.app N₀ (M.app P s))
    (fm : M.Map F I V) (fread : ∀ t, M.mem t I → M.Map (M.app F t) M.omega Keys)
    (words : ∀ z a k, M.mem (M.ordered z a) I → M.mem k M.omega →
      ∃ u, ExactBitPrefix M (M.app H k) a u ∧ M.app (M.app F (M.ordered z a)) k = M.ordered k u)
    (dMap : ∀ t d, M.mem t I → M.atPair D t d → M.Map d M.omega W)
    (global : ∀ s, M.mem s Keys → M.mem (M.app C s) (M.app N₀ s) ∧
      M.sub (M.app C s) (M.app Y₀ s) ∧ GlobalTestMeet M F D I M.omega s (M.app C s))
    (filter : ∀ s, M.mem s Keys → PowerFilter M (M.app Y₀ s) (M.app N₀ s))
    (complete : ∀ s, M.mem s Keys → CompleteOn M κ (M.app N₀ s))
    (scope : ∀ s A, M.mem s Keys → M.mem A (M.app N₀ s) → M.sub A (M.app Y₀ s))
    (streams : ∀ a, ∃ f y n c, M.Map f M.omega Keys ∧ M.Map y M.omega A₀ ∧ M.Map n M.omega B₀ ∧
      M.Map c M.omega VC ∧
      (∀ j, M.mem j M.omega → ∃ u, ExactBitPrefix M (M.app H j) a u ∧
        M.app f j = M.ordered j u ∧ M.app y j = M.app Y₀ (M.ordered j u) ∧
        M.app n j = M.app N₀ (M.ordered j u) ∧ M.app c j = M.app C (M.ordered j u)) ∧
      ∀ b j, M.mem b M.omega → M.mem j M.omega → M.sub b j →
        ∃ p, M.Map p (M.app y j) (M.app y b) ∧
          (∀ v, M.mem v (M.app y j) → M.sub (M.app p v) v) ∧
          MeasuresBy M (M.app y j) (M.app y b) (M.app n j) (M.app n b) p) :
    ∃ S Y' N' U Legal, M.Map Y' S CY ∧ M.Map N' S CN ∧ M.Map Legal S U ∧
      (∀ s, M.mem s S ↔ M.mem s QBase ∧ WeakKeyActive M π l r M.omega s M.empty M.one M.two) ∧
      (∀ s, M.mem s S → ∃ j n z a, WeakStageKey M s j n z a ∧
        WeakCandidateStage M π H l r M.omega j n z a ∧ AllEarlierWindows M H j n) ∧
      (∀ s, M.mem s S → M.app Y' s = M.app Y s ∧ M.app N' s = M.app N s) ∧
      ∀ s j n z a, M.mem s S → WeakStageKey M s j n z a →
        M.mem (M.app Legal s) (M.app N' s) ∧ ∀ g, M.mem g (M.app Legal s) ↔
          M.mem g (M.app Y' s) ∧ GlobalEarlierCandidateTests M I D M.omega z a j n g := by
  obtain ⟨S,sm,shape⟩ := actual_prewindowed_visible_key_stock eligible π l r
  have ssK : M.sub S QBase := fun s ss => ((sm _).mp ss).1
  obtain ⟨Ys,ys,ySub⟩ := restrict_map ym ssK
  obtain ⟨Ns,ns,nSub⟩ := restrict_map nm ssK
  have reads s (ss : M.mem s S) : M.app Ys s = M.app Y s ∧ M.app Ns s = M.app N s :=
    ⟨(map_at ym (ySub _ (ys.2 _ ss).2)).symm,(map_at nm (nSub _ (ns.2 _ ss).2)).symm⟩
  have pos s j n z a (ss : M.mem s S) (skey : WeakStageKey M s j n z a)
      (act : WeakCandidateStage M π H l r M.omega j n z a) :
      ∃ K, M.mem K (M.app Ns s) ∧ ∀ g, M.mem g K ↔
        M.mem g (M.app Ys s) ∧ GlobalEarlierCandidateTests M I D M.omega z a j n g := by
    obtain ⟨j',n',z',a',skey',_,windows⟩ := shape _ ss
    obtain ⟨ej,en,ez,ea⟩ := weak_stage_key_unique skey' skey
    subst j'; subst n'; subst z'; subst a'
    have jw := act.1
    obtain ⟨f,y,μ,c,fMap,_,_,cMap,localRead,proj⟩ := streams a
    obtain ⟨u,up,_,yy,nn,_⟩ := localRead j jw
    obtain ⟨raw,yp,np⟩ := prepared _ (ssK _ ss)
    obtain ⟨j',n',z',a',m,v,kp,hmv,vp,e⟩ := raw
    obtain ⟨ej,en,ez,ea⟩ := weak_stage_key_unique kp skey
    subst j'; subst n'; subst z'; subst a'
    have v' : ExactBitPrefix M (M.app H j) a v := (map_at hm hmv).symm ▸ vp
    have vu : v = u := finite_candidate_prefix_unique v' (fun x h => ((up _).mp h).1)
      (fun x h => ⟨fun xa => (up _).mpr ⟨h,xa⟩,fun ux => ((up _).mp ux).2⟩)
    subst v
    have dy : M.app Ys s = M.app y j := (reads _ ss).1.trans (yp.trans ((congrArg (M.app Y₀) e).trans yy.symm))
    have dn : M.app Ns s = M.app μ j := (reads _ ss).2.trans (np.trans ((congrArg (M.app N₀) e).trans nn.symm))
    rw [dy,dn]
    exact actual_original_prefix_tests_make_legal_stage ok wk jw hm fm fread words dMap windows
      fMap cMap localRead global filter complete scope proj
  obtain ⟨U,Legal,lm,lr⟩ := actual_model_legal_candidate_bank ys ns
    (fun s ss => by
      obtain ⟨j,n,z,a,key,act,_⟩ := shape _ ss
      exact ⟨j,n,z,a,key,act⟩) pos
  exact ⟨S,Ys,Ns,U,Legal,ys,ns,lm,sm,shape,reads,lr⟩

end IU13B1.NativeProjection
