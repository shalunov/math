import DouchaSingletonTree16410
import DouchaBaseReturn16410
import DouchaZeroPadding16410

/-! The actual decreasing branch of the signed interval-tree argument:
a measured exterior-count drop, not an assumed evaluation-tree rule. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private theorem padded_window_step {A C D E H c n w tags flags p oldSet first last k off cut scan : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E)
    (I : CountedInput M U.group Base.group.carrier Left.group.carrier Right.group.carrier c n w tags flags p oldSet)
    (cω : M.mem c M.omega)
    (lower : ∀ d, M.mem d c → ActualAtCount M U.group Base.group.carrier Left.group.carrier Right.group.carrier d)
    (G : SignedGroupChart M H) (ac : M.sub A H) (ce : M.sub H E)
    (select : ∃ colour, (colour = M.empty ∧ G.group.carrier = Left.group.carrier) ∨
      (colour = M.one ∧ G.group.carrier = Right.group.carrier))
    (hf : M.mem first n) (hl : M.mem last n) (fl : M.mem first (M.succ last))
    (fo : OutsideAt M w Base.group.carrier first) (lo : OutsideAt M w Base.group.carrier last)
    (win : WordInterval M U.group.carrier w first (M.succ last) k off cut)
    (S : WordScan U.group cut k scan) (F : M.Map cut k G.group.carrier)
    (base : M.mem (M.app scan k) Base.group.carrier) :
    BalancedTreeExists M U.group Base.group.carrier Left.group.carrier Right.group.carrier n w flags p := by
  classical
  have hn := I.length
  obtain ⟨f,emb,lit⟩ := signed_chart_inclusion Base U (fun x h => ce x (ac x h))
  obtain ⟨g,gEmb,gLit⟩ := signed_chart_inclusion G U ce
  obtain ⟨a,b,j,shift,padded,val,e,B,be,zFirst,zLast,W,VS,VF,vBase⟩ :=
    zero_pad_base_return Base G U ac ce emb lit hn hf hl fl I.word.words I.scanRead
      I.flagMap I.zeroBase fo lo win S F base
  have aω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ B.leftBound
  have bω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ B.rightBound
  have firstω := M.omega_ord.1 _ hn _ hf
  have fb : M.mem first b := B.rightLe.elim (fun eq => eq ▸ fl)
    (fun lt => M.omega_ord.2.1 _ bω _ lt _ fl)
  have ab : M.mem a b := B.leftLe.elim (fun eq => eq.symm ▸ fb)
    (fun lt => M.omega_ord.2.1 _ bω _ fb _ lt)
  have fa : ¬M.mem first a := fun bad =>
    not_self M _ (B.leftLe.elim (fun eq => eq ▸ bad)
      (fun lt => M.omega_ord.2.1 _ firstω _ lt _ bad))
  have vF := factor_scan_closed gEmb gLit W.length VS VF j ((M.mem_succ _ _).mpr (.inr rfl))
  have factor (i : M.obj) (ib : M.mem i b) (ia : ¬M.mem i a) : M.mem (M.app w i) G.group.carrier := by
    obtain ⟨t,tm,_,r⟩ := W.backward i ib ia
    exact r ▸ (VF.2 t tm).1
  obtain ⟨colour,isColour⟩ := select
  have factorColour : (colour = M.empty ∧ M.mem (M.app val j) Left.group.carrier) ∨
      (colour = M.one ∧ M.mem (M.app val j) Right.group.carrier) :=
    isColour.elim (fun h => .inl ⟨h.1,h.2 ▸ vF⟩) (fun h => .inr ⟨h.1,h.2 ▸ vF⟩)
  have wholeFactor : (∀ i, M.mem i b → ¬M.mem i a → M.mem (M.app w i) Left.group.carrier) ∨
      (∀ i, M.mem i b → ¬M.mem i a → M.mem (M.app w i) Right.group.carrier) :=
    isColour.elim (fun h => .inl (fun i ib ia => h.2 ▸ factor i ib ia))
      (fun h => .inr (fun i ib ia => h.2 ▸ factor i ib ia))
  by_cases whole : a = M.empty ∧ b = n
  · have unit : M.mem U.group.id Base.group.carrier :=
      (Base.identity.trans U.identity.symm) ▸ Base.group.unit_mem
    have across (i : M.obj) (im : M.mem i n) : M.mem i b ∧ ¬M.mem i a :=
      ⟨whole.2.symm ▸ im, fun h => M.laws.empty_spec _ (whole.1 ▸ h)⟩
    exact singleton_balanced_tree U.group hn I.scanRead I.identity unit
      (wholeFactor.elim (fun all => .inl (fun i im => all i (across i im).1 (across i im).2))
        (fun all => .inr (fun i im => all i (across i im).1 (across i im).2)))
  · have leftFlag (i : M.obj) (ain : a = M.succ i) : M.app flags i ≠ M.empty := by
      rcases B.leftNeighbor with z|⟨t,tn,at',nz⟩
      · exact (M.succ_ne i (ain.symm.trans z)).elim
      · have isucc : M.mem i (M.succ i) := (M.mem_succ _ _).mpr (.inr rfl)
        have iw : M.mem i M.omega := M.omega_ord.1 _ aω _ (ain.symm ▸ isucc)
        have tw := M.omega_ord.1 _ hn _ tn
        have eq := succ_inj M iw tw (ain.symm.trans at')
        exact eq.symm ▸ nz
    have rightFlag (hb : M.mem b n) : M.app flags b ≠ M.empty :=
      B.rightNeighbor.elim (fun eq => (not_self M n (eq ▸ hb)).elim) (fun h => h.2)
    obtain ⟨m,q,tags',flags',p',lift,before,after,Q⟩ :=
      padded_collapse U.group hn ab B.rightBound I.word I.scanRead I.flagMap I.zeroBase W VS vBase
        factorColour ⟨first,hf,fb,fa,fo⟩
    obtain ⟨s,old,next,K⟩ := Q.index
    have eq : before = oldSet := M.laws.ext _ _ (fun t => (Q.oldExterior t).trans (I.exterior t).symm)
    have sub : M.sub after m := fun t ht => ((Q.newExterior t).mp ht).1
    obtain ⟨d,dω,count⟩ := finite_of_le (sub_bound sub) K.len
    have dc := strict_exterior_count_index dω cω count I.count (eq ▸ Q.decrease)
    have actual : CountedInput M U.group Base.group.carrier Left.group.carrier Right.group.carrier d
        m q tags' flags' p' after :=
      ⟨K.len,Q.rows,Q.newScan,Q.flagsMap,Q.zeroBase,Q.wholeProduct.trans I.identity,Q.newExterior,count⟩
    obtain ⟨N,space,parent,depth,paths,beg,finish,v,T,oldLaw⟩ := lower d dc m q tags' flags' p' after actual
    obtain ⟨space',parent',depth',paths',lo',hi',v',attach,J⟩ :=
      lift_existing_interval_tree U.group hn ab B.rightBound vBase Q T oldLaw.geometry.laminar
    have newLaw := local_law_of_insertion U.group Q T J oldLaw hn ab B.rightBound vBase
      I.word.words I.zeroBase ⟨first,fb,fa,fo⟩ leftFlag rightFlag be zFirst zLast wholeFactor
    exact ⟨M.succ N,space',parent',depth',paths',lo',hi',v',J.code,newLaw⟩

/-- Build the real successor step from the signed base-return theorem.
The all-base, whole-window and proper contraction branches stay distinct. -/
theorem signed_balanced_tree_step {A C D E : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ac : M.sub A C) (ad : M.sub A D) (ce : M.sub C E) (de : M.sub D E)
    (exactBase : ∀ x, M.mem x C → M.mem x D → M.mem x A)
    (c : M.obj) (hc : M.mem c M.omega)
    (lower : ∀ d, M.mem d c → ActualAtCount M U.group Base.group.carrier Left.group.carrier Right.group.carrier d) :
    ActualAtCount M U.group Base.group.carrier Left.group.carrier Right.group.carrier c := by
  classical
  intro n w tags flags p oldSet I
  by_cases ext : ∃ t, M.mem t n ∧ OutsideAt M w Base.group.carrier t
  · obtain ⟨first,last,k,off,cut,s,hf,hl,fl,_,fo,lo,W,S,factor,base⟩ :=
      signed_contiguous_return_from_identity Base Left Right U ac ad ce de exactBase
        I.length I.word I.scanRead ext I.identity
    rcases factor with ⟨_,F⟩|⟨_,F⟩
    · exact padded_window_step Base Left Right U I hc lower Left ac ce ⟨M.empty,.inl ⟨rfl,rfl⟩⟩
        hf hl fl fo lo W S F base
    · exact padded_window_step Base Left Right U I hc lower Right ad de ⟨M.one,.inr ⟨rfl,rfl⟩⟩
        hf hl fl fo lo W S F base
  · have inBase (i : M.obj) (h : M.mem i n) : M.mem (M.app w i) Base.group.carrier :=
      Classical.byContradiction (fun bad => ext ⟨i,h,(outside_at_read I.word.words h).mpr bad⟩)
    obtain ⟨f,Emb,literal⟩ := signed_chart_inclusion Base Left ac
    have unit : M.mem U.group.id Base.group.carrier :=
      (Base.identity.trans U.identity.symm) ▸ Base.group.unit_mem
    exact singleton_balanced_tree U.group I.length I.scanRead I.identity unit
      (.inl (fun i h => literal _ (inBase i h) ▸ (Emb.1.1.2 _ (inBase i h)).1))

end IU16410.DouchaMixed

