import CanvasArithmetic1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}

theorem separated_table (c : Coded V P) (u : Generic P G) (o : V.obj) (f : u.Domain)
    (i : V.InfiniteCard k) (cc : Chain P k) (s : V.AtMost A k)
    (v : ∀ q, V.mem q C ↔ P.valid q) (y : V.Product A C Y) :
    ∃ W, V.sub W Y ∧ (∀ p q, V.mem p W → V.mem q W → p ≠ q → Separated P p q) ∧
      ∀ x, V.mem x A → (u.mem (inc u o x) f ↔ ∃ q ∈ G, V.atPair W x q) := by
  obtain ⟨T,_,_,e⟩ := nice_table c cc i s v y u o f
  obtain ⟨L,l⟩ := V.defineSet Y (fun t => Hit P T (π₀ V t) (π₁ V t))
    (IU1634.Native.hitDP c (DF.const _ _) (fieldDF V false (DF.input _)) (fieldDF V true (DF.input _)))
  obtain ⟨W,h,b,m⟩ := maximal L (separatedDP c) fun _ _ _ _ g k j => g k.symm j.symm
  have sub : V.sub W Y := fun _ a => ((l _).mp (h _ a)).1
  refine ⟨W,sub,b,?_⟩
  intro x hx
  rw [e _ hx]
  constructor
  · rintro ⟨p,hp,t⟩
    obtain ⟨r,hr,q,j,o⟩ := u.meet_below hp (ground_decides c u
      (R:=Hit P W x) (IU1634.Native.hitDP c (DF.const _ _) (DF.const _ _) (DF.input _))) (by
        intro a ap
        by_contra no
        have k : V.mem (V.ordered x a) L := (l _).mpr
          ⟨(y _).mpr ⟨_,_,hx,(v _).mpr ap.1,rfl⟩,by rw [π₀_pair,π₁_pair];exact ⟨_,t,ap⟩⟩
        apply no
        refine ⟨a,self ap.1,a,m _ k ?_,self ap.1⟩
        intro z hz
        obtain ⟨_,_,_,_,rfl⟩ := (y _).mp (sub _ hz)
        simp only [Separated,π₀_pair,π₁_pair]
        rintro rfl ⟨_,d,g⟩
        exact no ⟨_,d,_,hz,g⟩)
    exact ⟨q,u.weaker _ hr _ o,j⟩
  rintro ⟨p,hp,t⟩
  have k := ((l _).mp (h _ t)).2
  rw [π₀_pair,π₁_pair] at k
  obtain ⟨q,d,j⟩ := k
  exact ⟨_,u.weaker _ hp _ j,d⟩

def Early (g : System V) (i x r : V.obj) :=
  ∀ a b p, V.mem a (V.succ x) → V.mem b (V.succ x) →
    Offers V g.F i (V.ordered a b) p → V.sub (vertices V p) r

theorem earlyDP (g : System V) (i : V.obj) : Internal2 V (g.Early i) := by
  intro X C x r a b
  apply DP.every
  apply DP.every
  apply DP.every
  apply DP.imp (DP.mem (DF.here _).up.up a.up.up.up.succ)
  apply DP.imp (DP.mem (DF.here _).up a.up.up.up.succ)
  apply DP.imp
  · unfold Offers;slots1634
  exact DP.sub (vtDF V (DF.here _)) b.up.up.up
end System
end Canvas
end
end IU1634.Native
