import IU13BNativeRule5FrozenRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5.Scope
open HistoryMark _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}
  {U H Raw Names Codes E D P S c m g : V.obj}

/-- The graph convention in SharpQuantifierGraph. -/
def sharpAssignmentPush (V : ZFCModel.{0}) (g f x : V.obj) :=
  V.atPair f V.empty x ∧ ∀ n j y, V.mem n V.omega →
    j = V.succ n → V.atPair g n y → V.atPair f j y

theorem frozen_push_iff {f x : V.obj} (gm : V.Map g V.omega H) :
    sharpAssignmentPush V g f x ↔ Shift V g f x := by
  refine and_congr_right fun _ => ⟨fun h _ iw => h _ _ _ iw rfl (gm.2 _ iw).2,?_⟩
  rintro h n _ y nw rfl gy
  rw [← map_at gm gy]
  exact h _ nw

theorem frozen_shift_eq {f t x : V.obj} (fm : V.Map f V.omega H) (tm : V.Map t V.omega H)
    (a : Shift V g f x) (b : Shift V g t x) : f = t := by
  have eq (n : V.obj) (hn : V.mem n V.omega) : V.app f n = V.app t n := by
    rcases V.pred n hn with rfl|⟨m,hm,rfl⟩
    · exact (map_at fm a.1).trans (map_at tm b.1).symm
    · exact (map_at fm (a.2 _ hm)).trans (map_at tm (b.2 _ hm)).symm
  apply V.laws.ext
  intro p
  constructor
  · intro hp
    obtain ⟨n,hn,rfl⟩ := fm.1 p hp
    rw [eq n hn]
    exact (tm.2 n hn).2
  · intro hp
    obtain ⟨n,hn,rfl⟩ := tm.1 p hp
    rw [←eq n hn]
    exact (fm.2 n hn).2

theorem frozen_child_eq {t a b : V.obj}
    (sy : Syntax V P Raw) (cr : V.mem c Raw) (tw : V.mem t V.omega)
    (ha : ChildAt V U c t a) (hb : ChildAt V U c t b) : a = b := by
  obtain ⟨e,k,i,_,_,_,rfl,_,gr⟩ := (sy.2 _).mp cr
  have unbound {d} (x : ChildAt V U (raw V e k i) t d) :
      ∃ j, d = raw V e k j ∧ edge V e t i j := by
    obtain ⟨r,_,i',_,j,_,e',_,k',_,eq,er,ed,_,_,p,q⟩ := x
    exact root_child_iff.mp ⟨e',k',i',j,r,er,eq,ed,_,p,q⟩
  obtain ⟨j,rfl,ej⟩ := unbound ha
  obtain ⟨l,rfl,el⟩ := unbound hb
  rw [gr.1 _ _ _ _ tw ej el]

/-- The original quantifier checks every edge, and its mask demands
an actual child. The forward implication constructs a pushed graph.
The reverse uses both parser functionality and equality of push graphs. -/
theorem frozen_quant_iff {Bdy BF Q Body : V.obj}
    (sy : Syntax V P Raw) (tr : V.isTrans U) (ru : V.sub Raw U)
    (prod : V.Product Raw Names Codes) (env : ∀ g, V.mem g E ↔ V.Map g V.omega H)
    (nodes : V.Product Codes E D) (cr : V.mem c Raw) (mn : V.mem m Names) (gm : V.Map g V.omega H)
    (rel : V.Rel Raw Raw Bdy (fun x y => rootChild V x (tag V 7) y))
    (lift : V.Rel Codes Codes BF (frozenPacketEdge V Bdy))
    (quant : ∀ p, V.mem p Q ↔ V.mem p D ∧
      (∃ a e b, p = V.ordered a e ∧ V.atPair BF a b))
    (bound : ∀ p q, V.mem p D → V.atPair Body p q → V.mem q D)
    (body : ∀ p q, V.mem p D → V.mem q D →
      (V.atPair Body p q ↔ ∃ a b e t x, p = V.ordered a e ∧ q = V.ordered b t ∧
        V.atPair BF a b ∧ V.mem x H ∧ sharpAssignmentPush V e t x)) :
    (V.mem (V.ordered (V.ordered c m) g) Q ∧
      ∀ q, V.atPair Body (V.ordered (V.ordered c m) g) q → V.mem q S) ↔
    DirectAll V U H (tag V 7) Raw m g c S := by
  have pc := (prod _).mpr ⟨_,_,cr,mn,rfl⟩
  have nc := (nodes _).mpr ⟨_,_,pc,(env _).mpr gm,rfl⟩
  have read := frozen_packet_iff tr ru prod cr mn rel lift
  constructor
  · rintro ⟨q,test⟩
    obtain ⟨_,_,b,eq,h⟩ := ((quant _).mp q).2
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    obtain ⟨d,dr,rfl,rd⟩ := (read _).mp h
    refine ⟨d,dr,rd,?_⟩
    intro x xh
    obtain ⟨f,fm,st⟩ := shift_exists gm xh
    have nd := (nodes _).mpr ⟨_,_,(prod _).mpr ⟨_,_,dr,mn,rfl⟩,(env _).mpr fm,rfl⟩
    exact ⟨f,fm,st,test _ ((body _ _ nc nd).mpr
      ⟨_,_,_,_,x,rfl,rfl,h,xh,(frozen_push_iff gm).mpr st⟩)⟩
  · rintro ⟨d,dr,rd,test⟩
    refine ⟨(quant _).mpr ⟨nc,_,_,_,rfl,(read _).mpr ⟨_,dr,rfl,rd⟩⟩,?_⟩
    intro q hit
    have qd := bound _ _ nc hit
    obtain ⟨_,b,_,t,x,eq,rfl,edge,xh,push⟩ := (body _ _ nc qd).mp hit
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    obtain ⟨b',_,rfl,rb⟩ := (read _).mp edge
    have tm := (env _).mp (frozen_product nodes qd).2
    obtain ⟨f,fm,st,sat⟩ := test _ xh
    rw [frozen_child_eq sy cr (tag_nat _ _) rb rd,
      frozen_shift_eq tm fm ((frozen_push_iff gm).mp push) st]
    exact sat

end IU13B1.RankClock.Rule5.Scope
