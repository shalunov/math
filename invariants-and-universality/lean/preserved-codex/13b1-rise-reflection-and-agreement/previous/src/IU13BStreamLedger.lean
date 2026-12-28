import IU13BStreamOld

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

def Record (M : ZFCModel.{0}) (o c r j u : M.obj) :=
  ∃ K H, u = M.ordered K H ∧ TailSet M o c r j K ∧ ExtensionMap M o c r j H

theorem dRecord (M : ZFCModel.{0}) (o c r j u : ℕ) :
    M.D (fun v => Record M (v o) (v c) (v r) (v j) (v u)) := by
  unfold Record TailSet ExtensionMap
  repeat first | apply dCoherent | apply dValues | apply ZFCModel.D.graph | apply ZFCModel.D.atPair |
    apply ZFCModel.D.orderedEq | apply ZFCModel.D.atom | apply ZFCModel.D.iff |
    apply ZFCModel.D.every | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.imp

def Ledger (M : ZFCModel.{0}) (r V B : M.obj) :=
  M.Map V M.omega B ∧ ∀ j, M.mem j M.omega →
    ∃ K H, Entry M V j K H ∧ TailSet M M.omega (C M) r j K ∧ ExtensionMap M M.omega (C M) r j H

theorem ledger (M : ZFCModel.{0}) (r : M.obj) : ∃ V B, Ledger M r V B := by
  obtain ⟨F,f⟩ := M.map_space (C M) (C M)
  obtain ⟨B,b⟩ := M.cartesian (M.power (C M)) F
  obtain ⟨R,h⟩ := M.relate M.omega B (push M.omega (push (C M) (M.env r)))
    (fun v => Record M (v 2) (v 3) (v 4) (v 0) (v 1)) (by apply dRecord)
  change M.Rel M.omega B R (Record M M.omega (C M) r) at h
  obtain ⟨V,m,g⟩ := select h (fun j _ => by
    obtain ⟨K,k⟩ := tail_set M r j
    obtain ⟨H,u⟩ := build_map M r j
    exact ⟨M.ordered K H,(b _).mpr ⟨K,H,(M.laws.power_spec _ _).mpr
      (fun _ y => ((k _).mp y).1),(f _).mpr u.1,rfl⟩,K,H,rfl,k,u⟩)
  refine ⟨V,B,m,?_⟩
  intro j hj
  obtain ⟨K,H,q,k,u⟩ := g _ hj
  refine ⟨K,H,?_,k,u⟩
  unfold Entry
  rw [←q]
  exact (m.2 _ hj).2

theorem ledger_hit (s : Stream M r) (d : Ledger M r V B)
    (hx : real M x) (hy : real M y) (hj : M.mem j M.omega)
    (g : FixedFrom M M.omega (C M) r j x y) (w : Entry M P i x y) :
    Rank.Hit M P V j i := by
  obtain ⟨K,H,t,k,m⟩ := d.2 j hj
  exact ⟨K,H,x,y,t,w,(k _).mpr ⟨hx,coherent hj g⟩,fixed_map s hj m hx hy g⟩

theorem unique (s : Stream M r) (a : M.mem j M.omega) (b : M.mem l M.omega)
    (hx : real M x) (hy : real M y)
    (d : FixedFrom M M.omega (C M) r j u x)
    (e : FixedFrom M M.omega (C M) r l u y) : x = y := by
  apply M.laws.ext
  intro i
  by_cases v : M.mem i M.omega
  · obtain ⟨w,o,t,h⟩ := upper a b
    obtain ⟨n,hn,p,q⟩ := upper o (M.laws.infinity.1.2 _ v)
    have m := q _ ((M.mem_succ i i).mpr (.inr rfl))
    obtain ⟨k,hk,z⟩ := s n hn
    obtain ⟨f,c,_⟩ := term_total z hk u
    exact (d n hn (fun g => not_self M n (p _ (t _ g))) f c i m).symm.trans
      (e n hn (fun g => not_self M n (p _ (h _ g))) f c i m)
  exact iff_of_false (fun t => v ((M.laws.power_spec _ _).mp hx i t))
    fun t => v ((M.laws.power_spec _ _).mp hy i t)

end IU13B.ModelBT.Wadge.Rank.Successor
