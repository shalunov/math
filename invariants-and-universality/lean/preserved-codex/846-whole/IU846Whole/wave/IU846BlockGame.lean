import IU846Patch
import IU822Category

/-! The internal block game for an arbitrary given subset B of the tape
space. The payoff has no auxiliary lookup condition. We use the public
§8.2.2 block rules and prefix continuations with this different payoff. -/
open FirstOrder FirstOrder.Language IU822Internal
open IU822Internal.Code IU822Internal.Oracle IU822Internal.StrategyCoding
open IU822Internal.DiagProb IU822Internal.JoinProof IU822Internal.OpenRead
namespace IU846.Game
universe u
variable {M : Type u} [L.Structure M]

def wins (B z : M) :=
  firstIllegalII z ∨ (legal z ∧ ¬ ∃ r w, writes z r w ∧ mem r B)

def forces (B s b : M) :=
  (zero b → ∀ z, baire z → followsI z s → wins B z) ∧
  (¬ zero b → ∀ z, baire z → followsII z s → ¬ wins B z)

theorem definable {α : Type} (B z : α) :
    Expressible (M := M) (fun v => wins (v B) (v z)) :=
  dor (dfirstIllegalII z) (dand (dlegal z) (dnot (dex (dex (dand
    (dwrites (.inl (.inl z)) (.inl (.inr ())) (.inr ()))
    (dmem (.inl (.inr ())) (.inl (.inl B))))))))

theorem determined (h : M ⊨ zf) (ad : internalAD M) (B : M) :
    ∃ s b, strategy s ∧ forces B s b := by
  have dp : (Set.univ : Set M).Definable₁ L {z | wins B z} :=
    parameters (M := M) (n := 1) (k := 1)
      (definable (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![B]
  obtain ⟨D,e⟩ := zf_baireCarrier h
  obtain ⟨P,p⟩ := zf_separation h D dp
  obtain ⟨s,hs,first|second⟩ := ad P (fun z t => (e z).mp ((p _).mp t).1)
  · obtain ⟨o,ho⟩ := zf_empty h
    exact ⟨s,o,hs,fun _ z hz f => ((p z).mp (first _ hz f)).2,fun n => (n ho).elim⟩
  obtain ⟨o,_⟩ := zf_empty h
  obtain ⟨b,hb⟩ := zf_succ h o
  exact ⟨s,b,hs,fun a => (a o hb.self).elim,fun _ z hz f w =>
    second _ hz f ((p _).mpr ⟨(e _).mpr hz,w⟩)⟩

/-- First illegality must belong to the opponent. The parity argument
is the one of IU822Continue, now for the ordinary set payoff. -/
theorem forces.legalTurn (h : M ⊨ zf) {B s b z i : M}
    (hw : forces B s b) (hz : baire z) (fi : zero b → followsI z s)
    (fii : ¬zero b → followsII z s) (own : owns b i)
    (hp : priorLegal z i) : blockLegal z i := by
  obtain ⟨k,e,he,⟨hb,rfl⟩|⟨hb,hse⟩⟩ := own
  · rcases hw.1 hb z hz (fi hb) with ⟨l,f,j,hf,hj,prev,bad⟩|⟨all,_⟩
    · have hi := he.nat.2.2
      rcases compare_nat h hi (hf.nat.2.2.succ h hj) with lt|eq|gt
      · exact (bad (hp _ lt)).elim
      · subst j
        obtain rfl := (position_unique h hi).unique (y₁ := l) (y₂ := k)
          ⟨f,hf,.inr hj⟩ ⟨_,he,.inl rfl⟩
        obtain rfl := zf_add_unique h hf he
        exact (zf_no_mem_self h _ hj.self).elim
      exact prev _ gt
    exact all _ he.nat.2.2
  exact Classical.byContradiction fun bad =>
    hw.2 hb z hz (fii hb) (.inl ⟨k,e,i,he,hse,hp,bad⟩)

/-- Every regular input agreeing with the opening move fits it. -/
theorem forces.cylinder (h : M ⊨ zf) {B s b : M}
    (hw : forces B s b) (hs : strategy s) :
    ∃ x n, binary x ∧ nat n ∧ ∀ r, agrees r x n → openingFits s b r := by
  by_cases hb : zero b
  · obtain ⟨z,hz,fi,fii⟩ := zf_play h hs hs
    have own : owns b b := ⟨b,b,zf_add_zero h (hb.nat h) hb,.inl ⟨hb,rfl⟩⟩
    have hl := hw.legalTurn h hz (fun _ => fi) (fun _ => fii) own
      (fun j hj => (hb j hj).elim)
    obtain ⟨p,n,c,hp,_⟩ := hl
    obtain ⟨x,hx,hxp⟩ := hp.1.extend h
    refine ⟨x,n,hx,hp.1.length,?_⟩
    intro r rx y i hy hi _ hyi
    obtain rfl := zf_zero_unique h hi hb
    obtain ⟨q,a,hq,ha,hza⟩ := Continue.on_turn h (fun _ => fi) (fun _ => fii) own
    have hII : ¬zero i → followsII y s := fun hn => (hn hb).elim
    obtain ⟨t,d,ht,hd,hyd⟩ := Continue.on_turn h (fun _ => hyi) hII own
    obtain rfl := CodeChoice.prefix_eq h (fun j hj => (hb j hj).elim) hq ht
    obtain rfl := (hs.eval hq.1).unique ha hd
    have hpy := hp.transfer (z := y) (fun v => (hz.sameAt hy hza hyd v).mp)
    have hly := hw.legalTurn h hy (fun _ => hyi) hII own (fun j hj => (hb j hj).elim)
    exact safeAt.mk h hy hly hpy ⟨hxp.1, fun j hj v =>
      (hxp.2 j hj v).trans (rx j hj v).symm⟩
  obtain ⟨o,ho⟩ := zf_empty h
  obtain ⟨x,hx,_⟩ := zf_zeroBinary h ho
  exact ⟨x,o,hx,zero.nat h ho,fun _ _ _ _ _ _ h0 => (hb h0).elim⟩

end IU846.Game
