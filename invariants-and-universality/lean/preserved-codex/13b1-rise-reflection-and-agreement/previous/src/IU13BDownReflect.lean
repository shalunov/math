import IU13BDownClosure

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

/-! The subset X is usually nontransitive. Its copied relation is
internally well founded because every descending map would yield a
descending map into the original membership relation. -/
theorem no_descent (m : M.Map f M.omega X)
    (d : ∀ i j, M.mem i M.omega → M.mem j M.omega →
      (M.atPair R i j ↔ M.mem (M.app f i) (M.app f j))) : Founded M R := by
  apply (breaks_iff M R).mpr
  intro b mb
  obtain ⟨A,t⟩ := M.cut X (push b (M.env f))
    (fun u => ∃ n i, M.atPair (u 1) n i ∧ M.atPair (u 2) i (u 0)) (by int16410)
  change ∀ x, M.mem x A ↔ M.mem x X ∧ ∃ n i, M.atPair b n i ∧ M.atPair f i x at t
  have yes (n) (hn : M.mem n M.omega) : M.mem (M.app f (M.app b n)) A :=
    (t _).mpr ⟨(m.2 _ (mb.2 _ hn).1).1,n,_,(mb.2 _ hn).2,(m.2 _ (mb.2 _ hn).1).2⟩
  obtain ⟨x,hx,w⟩ := M.laws.foundation A (nonempty_set (yes _ M.laws.infinity.1.1))
  obtain ⟨_,n,i,k,l⟩ := (t x).mp hx
  have hn := (pair_domain mb k).1
  have sn := M.laws.infinity.1.2 _ hn
  rw [←map_at m l,←map_at mb k] at w
  exact ⟨n,hn,fun e => w _ ((d _ _ (mb.2 _ sn).1 (mb.2 _ hn).1).mp e) (yes _ sn)⟩

theorem reflect (tr : M.isTrans T) (p : Paired M T) (s : M.sub M.omega T)
    (xt : M.mem x T) (yt : M.mem y T) (wt : M.mem w T)
    (hx : real M x) (hy : real M y) (hw : real M w) (φ : Formula)
    (v : Sat M T M.mem (push x (push y (M.env w))) φ) : CandidateTruth M φ w x y := by
  obtain ⟨F,a,r⟩ := skolem M T φ
  obtain ⟨G,b,q⟩ := skolem M T incl
  obtain ⟨H,u,sub,sub'⟩ := combine a b
  obtain ⟨X,l,⟨f,m,inj,o⟩,pair,st,n,xx,yx,wx⟩ := subset p u s xt yt wt
  obtain ⟨i,hi,ix⟩ := o x xx
  obtain ⟨j,hj,jy⟩ := o y yx
  obtain ⟨k,hk,kw⟩ := o w wx
  obtain ⟨h,ph⟩ := pairing_exists M
  obtain ⟨z,_,key⟩ := writes ph (tags M) m x y
  obtain ⟨R,d⟩ := decode M h M.empty z
  have edges (a b) (ha : M.mem a M.omega) (hb : M.mem b M.omega) :=
    (d.2 _ _ ha hb).trans (key.rel _ _ ha hb)
  have ex := ext tr q l pair (fun _ c => st _ (sub' _ c)) m inj o edges
  have el := r X l pair (fun _ c => st _ (sub _ c)) f R m inj o edges
  have eq : M.app f ∘ push i (push j (M.env k)) = push x (push y (M.env w)) := by
    funext i'
    rcases i' with _|_|n'
    · exact ix
    · exact jy
    exact kw
  refine sound hx hy hw d (no_descent m edges) (s := M.one)
    ⟨(ext_iff d).mpr ex,encoder_naturals key n o,i,hi,j,hj,k,hk,
      encoder_represents key hi hx ix (fun _ hn => (key.args _ hn).1),
      encoder_represents key hj hy jy (fun _ hn => (key.args _ hn).2),
      encoder_represents key hk hw kw (fun _ _ => Iff.rfl),?_⟩ key.args
  have vals : ∀ n, M.mem (push i (push j (M.env k)) n) M.omega := by
    rintro (_|_|n')
    · exact hi
    · exact hj
    exact hk
  rw [decoded_sat d φ _ vals,el _ vals,eq]
  exact v

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
