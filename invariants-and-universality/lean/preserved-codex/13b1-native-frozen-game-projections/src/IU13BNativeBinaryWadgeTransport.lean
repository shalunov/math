import IU13BNativeBinaryWadgeArena
import IU13BNativeCausalWadgeLead
import RelayGameJoinAbiNative

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel

namespace IU13B.ModelBT.Wadge
open IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}} {d a b P D pad pack f g h R W A : M.obj}

/-- Simulate the ordinary leading strategy against a legal packed reply.
The declared dummy-bit sanction ensures the decoded original leader wins. -/
theorem native_binary_lead_token
    (c : MicroRealCodec M d a b P D pad pack f g h)
    (arena : M.Rel (M.power M.omega) (M.power M.omega) R (BinaryWadgeLead M d f g h W A))
    {F : M.obj} (causal : LeadCausal M F)
    (winner : ∀ y, real M y → M.atPair R (M.app F y) y) :
    ∃ S, winsI M W A S := by
  obtain ⟨T,mt,te⟩ := Rank.compose_map c.pack_map causal.1
  obtain ⟨X,mx,xe⟩ := Rank.compose_map mt c.out₀_map
  have value (e u v : M.obj) (he : real M e) (hu : real M u) (hv : real M v) :
      M.app X (M.ordered e (M.ordered u v)) =
        M.app f (M.app F (M.app pack (M.ordered e (M.ordered u v)))) := by
    have d := c.triple_mem he hu hv
    rw [xe _ d,te _ d]
  have mc : LeadTripleCausal M D X := by
    refine ⟨mx,?_⟩
    intro i hi e u v e' u' v' he hu hv he' hu' hv' se su sv
    rw [value e u v he hu hv,value e' u' v' he' hu' hv']
    let y := M.app pack (M.ordered e (M.ordered u v))
    let y' := M.app pack (M.ordered e' (M.ordered u' v'))
    have hr : real M y := (c.pack_map.2 _ (c.triple_mem he hu hv)).1
    have hr' : real M y' := (c.pack_map.2 _ (c.triple_mem he' hu' hv')).1
    have rd := (c.layout.blocks.1.2 _ hi).1
    have sam : same M (M.app d i) y y' := micro_pack_prefix c.layout
      (c.pack_read e u v he hu hv) (c.pack_read e' u' v' he' hu' hv')
      he hu hv he' hu' hv' hi se su sv
    exact (c.outRead .first (causal.1.2 _ hr).1 hi).trans
      ((causal.2 _ rd _ _ hr hr' sam).trans (c.outRead .first (causal.1.2 _ hr').1 hi).symm)
  apply native_winsI_of_causal_triple c.pair c.triple mc
  intro e u v he hu hv ue ve bad
  let y := M.app pack (M.ordered e (M.ordered u v))
  have hy : real M y := (c.pack_map.2 _ (c.triple_mem he hu hv)).1
  have hl := (causal.1.2 _ hy).1
  have no := ((arena.2 _ _ hl hy).mp (winner y hy)).2
  apply no
  apply (c.decoded_iff hl hy).mpr
  have re : M.app f y = e := c.decode_pack he hu hv .first
  have ru : M.app g y = u := c.decode_pack he hu hv .second
  have rv : M.app h y = v := c.decode_pack he hu hv .third
  rw [re,ru,rv,← value e u v he hu hv]
  exact ⟨ue,ve,bad⟩

/-- Decode one projected reply stream. Causality uses the exact original
completed leading bit in all three micro-rounds of its round. -/
theorem native_micro_reply_causal
    (c : MicroRealCodec M d a b P D pad pack f g h)
    {G K : M.obj} (causal : ReplyCausal M G) (s : MicroTape)
    (mk : M.Map K (M.power M.omega) (M.power M.omega))
    (val : ∀ x, real M x →
      M.app K x = M.app (s.pick f g h) (M.app G (M.app pad x))) :
    ReplyCausal M K := by
  refine ⟨mk,?_⟩
  intro i hi x x' hx hx' sam
  rw [val x hx,val x' hx']
  have pp := (c.pad_map.2 _ hx).1
  have pp' := (c.pad_map.2 _ hx').1
  have slot := c.layout.slot s hi
  have eq := micro_push_prefix c.layout (c.pad_read _ hx) (c.pad_read _ hx') hx hx' hi slot sam
  exact (c.outRead s (causal.1.2 _ pp).1 hi).trans
    ((causal.2 _ ((c.layout.slot_map s).2 _ hi).1 _ _ pp pp' eq).trans
      (c.outRead s (causal.1.2 _ pp').1 hi).symm)

/-- Simulate the ordinary reply strategy against a legal padded lead.
The exact sanction makes both original subset tests consequences of
winning, rather than additional assumptions on the strategy. -/
theorem native_binary_reply_token
    (c : MicroRealCodec M d a b P D pad pack f g h)
    (arena : M.Rel (M.power M.omega) (M.power M.omega) R (BinaryWadgeLead M d f g h W A))
    {G : M.obj} (causal : ReplyCausal M G)
    (winner : ∀ x, real M x → ¬ M.atPair R x (M.app G x)) :
    ∃ H U V, winsII M W A H U V := by
  obtain ⟨T,mt,te⟩ := Rank.compose_map c.pad_map causal.1
  obtain ⟨E,me,ee⟩ := Rank.compose_map mt c.out₀_map
  obtain ⟨U,mu,ue⟩ := Rank.compose_map mt c.out₁_map
  obtain ⟨V,mv,ve⟩ := Rank.compose_map mt c.out₂_map
  have eVal (x) (hx : real M x) :
      M.app E x = M.app f (M.app G (M.app pad x)) := by rw [ee _ hx,te _ hx]
  have uVal (x) (hx : real M x) :
      M.app U x = M.app g (M.app G (M.app pad x)) := by rw [ue _ hx,te _ hx]
  have vVal (x) (hx : real M x) :
      M.app V x = M.app h (M.app G (M.app pad x)) := by rw [ve _ hx,te _ hx]
  have ec := native_micro_reply_causal c causal .first me eVal
  have uc := native_micro_reply_causal c causal .second mu uVal
  have vc := native_micro_reply_causal c causal .third mv vVal
  have correct (x) (hx : real M x) : M.sub (M.app U x) (M.app E x) ∧
      M.sub (M.app V x) (M.app E x) ∧ winII M M.omega W A x (M.app E x) (M.app U x) (M.app V x) := by
    let l := M.app pad x
    let r := M.app G l
    have hl : real M l := (c.pad_map.2 _ hx).1
    have hr : real M r := (causal.1.2 _ hl).1
    have yes : DecodedMicroReply M f g h W A l r :=
      Classical.byContradiction (fun no =>
        winner l hl ((arena.2 _ _ hl hr).mpr ⟨c.padded_legal hx,no⟩))
    have v := (c.decoded_iff hl hr).mp yes
    change M.sub (M.app g (M.app G (M.app pad x))) (M.app f (M.app G (M.app pad x))) ∧
      M.sub (M.app h (M.app G (M.app pad x))) (M.app f (M.app G (M.app pad x))) ∧
      winII M M.omega W A (M.app f (M.app pad x)) (M.app f (M.app G (M.app pad x)))
        (M.app g (M.app G (M.app pad x))) (M.app h (M.app G (M.app pad x))) at v
    rw [c.decode_pad hx,← eVal x hx,← uVal x hx,← vVal x hx] at v
    exact v
  exact native_winsII_of_causal_maps ec uc vc
    (fun x hx => (correct x hx).1) (fun x hx => (correct x hx).2.1) (fun x hx => (correct x hx).2.2)

/-- Either ordinary winner transports to an actual original internal Wadge
token strategy in the same model. -/
theorem native_binary_winner (c : MicroRealCodec M d a b P D pad pack f g h)
    (arena : M.Rel (M.power M.omega) (M.power M.omega) R (BinaryWadgeLead M d f g h W A))
    (result : won M R) : determined M W A := by
  rcases won.native_iff.mp result with ⟨F,hF,wF⟩|⟨G,hG,wG⟩
  · exact .inl (native_binary_lead_token c arena hF wF)
  · exact .inr (native_binary_reply_token c arena hG wG)

/-- The actual internal codec and its two-winner transfer are produced for
the original payoff. Determinacy of this binary game is still a separate
mathematical assertion, not assumed as a property of the codec. -/
theorem native_binary_wadge_reduction (M : ZFCModel.{0}) (W A : M.obj) :
    ∃ d a b P D pad pack f g h R, MicroRealCodec M d a b P D pad pack f g h ∧
      M.Rel (M.power M.omega) (M.power M.omega) R (BinaryWadgeLead M d f g h W A) ∧
      (won M R → determined M W A) := by
  obtain ⟨d,a,b,P,D,pad,pack,f,g,h,c⟩ := micro_real_codec M
  obtain ⟨R,arena⟩ := native_binary_wadge_payoff M d f g h W A
  exact ⟨d,a,b,P,D,pad,pack,f,g,h,R,c,arena,native_binary_winner c arena⟩


/-- Any original coded payoff reads the very same legal transcript relation,
not only the particular relation returned by the original Separation proof. -/
theorem native_coded_payoff_read {Q K x e u v : M.obj}
    (pair : M.Product (M.power M.omega) (M.power M.omega) K)
    (payoff : coded_payoff M K W A Q)
    (hx : real M x) (he : real M e) (hu : real M u) (hv : real M v)
    (ue : M.sub u e) (ve : M.sub v e) :
    M.atPair Q (M.ordered x e) (M.ordered u v) ↔ winII M M.omega W A x e u v := by
  rw [payoff.2 _ _ ((pair _).mpr ⟨x,e,hx,he,rfl⟩) ((pair _).mpr ⟨u,v,hu,hv,rfl⟩)]
  constructor
  · rintro ⟨x',e',u',v',p,q,_,_,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) q
    exact h
  · exact fun w => ⟨x,e,u,v,rfl,rfl,ue,ve,w⟩

/-- Exact code-level identity between the sanctioned binary arena and the
original same-model four-real payoff object. -/
theorem native_binary_coded_read {Q K l r : M.obj}
    (c : MicroRealCodec M d a b P D pad pack f g h)
    (arena : M.Rel (M.power M.omega) (M.power M.omega) R (BinaryWadgeLead M d f g h W A))
    (pair : M.Product (M.power M.omega) (M.power M.omega) K)
    (payoff : coded_payoff M K W A Q) (hl : real M l) (hr : real M r) :
    M.atPair R l r ↔ LeadMicroLegal M d l ∧
      ¬ (M.sub (M.app g r) (M.app f r) ∧ M.sub (M.app h r) (M.app f r) ∧
        M.atPair Q (M.ordered (M.app f l) (M.app f r)) (M.ordered (M.app g r) (M.app h r))) := by
  rw [arena.2 _ _ hl hr]
  unfold BinaryWadgeLead
  rw [c.decoded_iff hl hr]
  apply and_congr_right
  intro _
  apply not_congr
  apply and_congr_right
  intro ue
  apply and_congr_right
  intro ve
  exact (native_coded_payoff_read pair payoff (c.out₀_map.2 _ hl).1 (c.out₀_map.2 _ hr).1
    (c.out₁_map.2 _ hr).1 (c.out₂_map.2 _ hr).1 ue ve).symm

end IU13B.ModelBT.Wadge
