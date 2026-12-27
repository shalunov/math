import DiagramBounds1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

def Entry (M : ZFCModel.{0}) (O I two ω k Q z t : M.obj) :=
  ∃ A m e i d L R S, L = M.ordered A e ∧ R = M.ordered L i ∧ S = M.ordered m d ∧
    z = M.ordered R S ∧ GuestFormula M O I two ω k Q A m e i d t

theorem dEntry (M : ZFCModel.{0}) (O I two ω k Q z t : Nat) :
    M.D (fun s => Entry M (s O) (s I) (s two) (s ω) (s k) (s Q) (s z) (s t)) := by
  unfold Entry
  repeat first | apply dGuest | apply D.orderedEq | apply D.some | apply D.both

def Member (M : ZFCModel.{0}) (k Q z t : M.obj) :=
  ∃ H : GroupCode M, ∃ d, z = diagram H d ∧ Guest H k Q d t

variable {Z Q z : M.obj}

theorem entry_iff (h : Fractions M Q) :
    Entry M M.empty M.one (frac (twoRadius M)) M.omega k Q z t ↔ Member M k Q z t := by
  constructor
  · rintro ⟨A,m,e,i,d,_,_,_,rfl,rfl,rfl,rfl,g⟩
    obtain ⟨H,rfl,rfl,rfl,rfl⟩ := group_of_laws g.2.1
    exact ⟨H,d,rfl,(guest_iff H h).mp g⟩
  · rintro ⟨H,d,rfl,g⟩
    exact ⟨H.carrier,H.mul,H.id,H.inv,d,_,_,_,rfl,rfl,rfl,rfl,(guest_iff H h).mpr g⟩

theorem same_diagram {H : GroupCode M} {d r : M.obj} (e : diagram G d = diagram H r) :
    G = H ∧ d = r := by
  cases G
  cases H
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj e
  exact ⟨rfl,rfl⟩

theorem member_unique {s : M.obj} (a : Member M k Q z t) (b : Member M k Q z s) : t = s := by
  obtain ⟨H,d,rfl,g⟩ := a
  obtain ⟨J,r,e,j⟩ := b
  obtain ⟨rfl,rfl⟩ := same_diagram H e
  exact topology_unique H g.gauge j.gauge

def Roster (M : ZFCModel.{0}) (k Q Z T : M.obj) :=
  M.Map T Z (M.power (M.power k)) ∧
    ∀ z t, Member M k Q z t ↔ M.mem z Z ∧ M.app T z = t

/-- One internal set chosen before the guest, containing exactly the
    admissible diagrams. The topology graph has actual sets of opens as values. -/
theorem roster {κ : M.obj} (hk : M.InfiniteCard k) (u : M.Next k κ)
    (v : M.Equinum (M.power k) κ) (q : Fractions M Q) (count : M.AtMost Q M.omega) :
    ∃ Z T, M.AtMost Z κ ∧ Roster M k Q Z T := by
  obtain ⟨B,size,box⟩ := diagram_box hk u v count
  let env := push M.empty (push M.one (push (frac (twoRadius M)) (push M.omega (push k (M.env Q)))))
  obtain ⟨Z,c⟩ := M.cut B env
    (fun s => ∃ t, Entry M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) t)
    (by apply D.some; apply dEntry)
  have read (z) : M.mem z Z ↔ ∃ t, Member M k Q z t := by
    constructor
    · intro hz
      obtain ⟨_,t,e⟩ := (c _).mp hz
      exact ⟨t,(entry_iff q).mp e⟩
    · rintro ⟨t,h⟩
      have a := (entry_iff q).mpr h
      obtain ⟨H,d,rfl,g⟩ := h
      exact (c _).mpr ⟨box H d t g,t,a⟩
  obtain ⟨L,l⟩ := M.relate Z (M.power (M.power k)) env
    (fun s => Entry M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1)) (by apply dEntry)
  change M.Rel Z (M.power (M.power k)) L
    (Entry M M.empty M.one (frac (twoRadius M)) M.omega k Q) at l
  obtain ⟨T,m,e⟩ := ZFCModel.select l (fun z hz => by
    obtain ⟨t,h⟩ := (read _).mp hz
    refine ⟨t,(M.laws.power_spec _ _).mpr ?_,(entry_iff q).mpr h⟩
    obtain ⟨H,d,_,g⟩ := h
    exact fun V hv => (M.laws.power_spec _ _).mpr
      (fun y hy => g.subset _ (g.metric.subsets _ hv _ hy)))
  refine ⟨Z,T,ZFCModel.trans (sub_bound (b := B) (fun _ h => ((c _).mp h).1)) size,
    m,fun z t => ⟨?_,?_⟩⟩
  · intro h
    have hz := (read _).mpr ⟨t,h⟩
    exact ⟨hz,member_unique ((entry_iff q).mp (e _ hz)) h⟩
  · rintro ⟨hz,rfl⟩
    exact (entry_iff q).mp (e _ hz)

end IU1796.Ground
