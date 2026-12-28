import IU13BNativeMicroMoveMaps
import IU13BGmReceiver

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel

namespace IU13B.ModelBT.Wadge
variable {M : ZFCModel.{0}}

/-- All maps are first-order objects of the original model. The two players use
the same internal clock and reply-tape projections. -/
structure MicroRealCodec (M : ZFCModel.{0})
    (d a b P D pad pack out₀ out₁ out₂ : M.obj) : Prop where
  layout : MicroLayout M d a b
  pair : M.Product (M.power M.omega) (M.power M.omega) P
  triple : M.Product (M.power M.omega) P D
  pad_map : M.Map pad (M.power M.omega) (M.power M.omega)
  pad_read : ∀ x, real M x → MicroPush M d x (M.app pad x)
  pack_map : M.Map pack D (M.power M.omega)
  pack_read : ∀ e u v, real M e → real M u → real M v →
    MicroPack M d a b e u v (M.app pack (M.ordered e (M.ordered u v)))
  out₀_map : M.Map out₀ (M.power M.omega) (M.power M.omega)
  out₁_map : M.Map out₁ (M.power M.omega) (M.power M.omega)
  out₂_map : M.Map out₂ (M.power M.omega) (M.power M.omega)
  out₀_read : ∀ y, real M y → MicroPull M d y (M.app out₀ y)
  out₁_read : ∀ y, real M y → MicroPull M a y (M.app out₁ y)
  out₂_read : ∀ y, real M y → MicroPull M b y (M.app out₂ y)

theorem micro_real_codec (M : ZFCModel.{0}) :
    ∃ d a b P D pad pack f g h, MicroRealCodec M d a b P D pad pack f g h := by
  obtain ⟨d,a,b,l⟩ := micro_layout M
  obtain ⟨P,pp⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨D,dd⟩ := M.cartesian (M.power M.omega) P
  obtain ⟨pad,mp,hp⟩ := micro_push_map M d
  obtain ⟨pack,mq,hq⟩ := micro_pack_map pp dd d a b
  obtain ⟨f,mf,hf⟩ := micro_pull_map M d
  obtain ⟨g,mg,hg⟩ := micro_pull_map M a
  obtain ⟨h,mh,hh⟩ := micro_pull_map M b
  exact ⟨d,a,b,P,D,pad,pack,f,g,h,l,pp,dd,mp,hp,mq,hq,mf,mg,mh,hf,hg,hh⟩

variable {d a b P D pad pack f g h l r x e u v W A i : M.obj}

theorem MicroRealCodec.triple_mem (c : MicroRealCodec M d a b P D pad pack f g h)
    (he : real M e) (hu : real M u) (hv : real M v) :
    M.mem (M.ordered e (M.ordered u v)) D :=
  (c.triple _).mpr ⟨e,_,he,(c.pair _).mpr ⟨u,v,hu,hv,rfl⟩,rfl⟩

theorem MicroRealCodec.outMap (c : MicroRealCodec M d a b P D pad pack f g h) (s : MicroTape) :
    M.Map (s.pick f g h) (M.power M.omega) (M.power M.omega) := by
  cases s
  · exact c.out₀_map
  · exact c.out₁_map
  · exact c.out₂_map

theorem MicroRealCodec.outRead (c : MicroRealCodec M d a b P D pad pack f g h)
    (s : MicroTape) (hy : real M r) (hi : M.mem i M.omega) :
    M.mem i (M.app (s.pick f g h) r) ↔ M.mem (M.app (s.pick d a b) i) r := by
  have p : MicroPull M (s.pick d a b) r (M.app (s.pick f g h) r) := by
    cases s
    · exact c.out₀_read _ hy
    · exact c.out₁_read _ hy
    · exact c.out₂_read _ hy
  exact (p _ hi).trans (slotPreimage_apply (c.layout.slot_map s) hi)

theorem MicroRealCodec.decode_pad (c : MicroRealCodec M d a b P D pad pack f g h)
    (hx : real M x) : M.app f (M.app pad x) = x := by
  have hy := (c.pad_map.2 _ hx).1
  exact real_ext (c.out₀_map.2 _ hy).1 hx (fun _ i =>
    (c.outRead .first hy i).trans (micro_push_root_read c.layout (c.pad_read _ hx) hx i))

theorem MicroRealCodec.decode_pack (c : MicroRealCodec M d a b P D pad pack f g h)
    (he : real M e) (hu : real M u) (hv : real M v) (s : MicroTape) :
    M.app (s.pick f g h) (M.app pack (M.ordered e (M.ordered u v))) = s.pick e u v := by
  have hy := (c.pack_map.2 _ (c.triple_mem he hu hv)).1
  have hz : real M (s.pick e u v) := by cases s <;> assumption
  exact real_ext ((c.outMap s).2 _ hy).1 hz (fun _ i =>
    (c.outRead s hy i).trans (micro_pack_read c.layout (c.pack_read e u v he hu hv) he hu hv s i))

/-- The leading player forfeits by setting a dummy micro-round bit. -/
def LeadMicroLegal (M : ZFCModel.{0}) (d l : M.obj) : Prop :=
  ∀ k, M.mem k l → ∃ i, M.mem i M.omega ∧ M.atPair d i k

theorem MicroRealCodec.padded_legal (c : MicroRealCodec M d a b P D pad pack f g h)
    (hx : real M x) : LeadMicroLegal M d (M.app pad x) := by
  intro k hk
  have r := (c.pad_map.2 _ hx).1
  obtain ⟨i,z,w⟩ := (c.pad_read _ hx _ ((M.laws.power_spec _ _).mp r _ hk)).mp hk
  exact ⟨i,(M.laws.power_spec _ _).mp hx _ z,w⟩

/-- The exact decoded replying payoff checks both subset legality constraints
and then the original same-model winII predicate. -/
def DecodedMicroReply (M : ZFCModel.{0}) (f g h W A l r : M.obj) : Prop :=
  ∃ x e u v, M.atPair f l x ∧ M.atPair f r e ∧ M.atPair g r u ∧ M.atPair h r v ∧
    M.sub u e ∧ M.sub v e ∧ winII M M.omega W A x e u v

/-- Orientation is that of Loom.won: membership wins for the leading
player. Illegal lead bits lose; against a legal lead, illegal replies lose. -/
def BinaryWadgeLead (M : ZFCModel.{0}) (d f g h W A l r : M.obj) : Prop :=
  LeadMicroLegal M d l ∧ ¬ DecodedMicroReply M f g h W A l r

theorem native_binary_wadge_payoff (M : ZFCModel.{0}) (d f g h W A : M.obj) :
    ∃ R, M.Rel (M.power M.omega) (M.power M.omega) R (BinaryWadgeLead M d f g h W A) := by
  obtain ⟨R,c⟩ := M.relate (M.power M.omega) (M.power M.omega)
    (push M.omega (push d (push f (push g (push h (push W (M.env A)))))))
    (fun s =>
      (∀ k, M.mem k (s 0) → ∃ i, M.mem i (s 2) ∧ M.atPair (s 3) i k) ∧
      ¬ ∃ x e u v, M.atPair (s 4) (s 0) x ∧ M.atPair (s 4) (s 1) e ∧
        M.atPair (s 5) (s 1) u ∧ M.atPair (s 6) (s 1) v ∧ M.sub u e ∧ M.sub v e ∧
        winII M (s 2) (s 7) (s 8) x e u v)
    (by repeat first | apply winII_def | apply D.some | apply D.both | apply D.neg |
        apply D.every | apply D.imp | apply D.atom | apply D.atPair | apply D.sub)
  exact ⟨R,c⟩

theorem MicroRealCodec.decoded_iff (c : MicroRealCodec M d a b P D pad pack f g h)
    (hl : real M l) (hr : real M r) :
    DecodedMicroReply M f g h W A l r ↔
      M.sub (M.app g r) (M.app f r) ∧ M.sub (M.app h r) (M.app f r) ∧
        winII M M.omega W A (M.app f l) (M.app f r) (M.app g r) (M.app h r) := by
  constructor
  · rintro ⟨x,e,u,v,fx,fe,gu,hv,ue,ve,p⟩
    rw [map_at c.out₀_map fx,map_at c.out₀_map fe,map_at c.out₁_map gu,map_at c.out₂_map hv] at *
    exact ⟨ue,ve,p⟩
  · rintro ⟨ue,ve,p⟩
    exact ⟨_,_,_,_,(c.out₀_map.2 _ hl).2,(c.out₀_map.2 _ hr).2,(c.out₁_map.2 _ hr).2,
      (c.out₂_map.2 _ hr).2,ue,ve,p⟩

end IU13B.ModelBT.Wadge
