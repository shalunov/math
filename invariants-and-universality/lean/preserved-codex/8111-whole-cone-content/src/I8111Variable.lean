import I8111Objects

/-! Uniform formulas for actual trees, strategies, projections and levels. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M}


theorem TV.depth (a : TV C R) (b : V C u) : Num C (fun i => TreeGame.depth (R i) (u i)) :=
  lengthD a.alphabet b

theorem TV.path (a : TV C R) (b : V C u) : D C (fun i => Path (R i) (u i)) := by
  apply D.and (mapsD (V.const _) a.alphabet b)
  apply D.allN
  exact (cutD b.up (Num.norm (V.last C))).mem a.nodes.up

theorem TV.turns (a : TV C R) (r : Prop) (b : V C u) :
    V C (fun i => TreeGame.turns (R i) r (u i)) :=
  let l := a.up.depth (V.last C)
  partD (P:=fun i h => Turn r (TreeGame.depth (R i) h) ∧ M.mem (TreeGame.depth (R i) h).v (u i))
    a.nodes ((turnD r l).and (l.v.mem b.up))

theorem TV.legal (a : TV C R) (r : Prop) (b : V C u) (f : V C v) :
    D C (fun i => Legal (R i) r (u i) (v i)) := by
  have l := a.turns r b
  apply D.and (mapsD l a.alphabet f)
  apply D.all
  let w := V.last C
  exact (w.mem l.up).imp ((snocD w (a.up.depth w) (f.up.rd w)).mem a.nodes.up)

theorem TV.stock (a : TV C R) (r : Prop) (b : V C u) :
    V C (fun i => TreeGame.stock (R i) r (u i)) :=
  partD (P:=fun i => Legal (R i) r (u i)) (powD (powD (powD (a.nodes.pair a.alphabet).su)))
    (a.up.legal r b.up (V.last _))

theorem TV.trim (a : TV C R) (r : Prop) (b : V C u) (l : Num C i) :
    V C (fun t => TreeGame.trim (R t) r (u t) (i t)) := clipD (a.turns r l.v) b

theorem TV.projection (a : TV C R) (b : TV C S₀) (x : V C u) :
    D C (fun i => Projection (R i) (S₀ i) (u i)) := by
  have d : D C (fun i => IsProjection (R i) (S₀ i) (u i)) := by
    let f := V.last C
    let e := a.up.depth f
    let g := x.up.rd f
    let h := f.mem a.nodes.up
    let n := Num.norm (V.last C.up)
    apply D.and (mapsD a.nodes b.nodes x)
    apply D.and
    · apply D.all
      exact h.imp ((b.up.depth g).eq e)
    apply D.all
    apply D.imp h
    apply D.allN
    exact (n.le e.up).imp ((cutD g.up n).eq (x.up.up.rd (cutD f.up n)))
  exact d.congr fun _ => ⟨fun ⟨p,q,r⟩ => ⟨p,q,r⟩,fun h => ⟨h.maps,h.length,h.initial⟩⟩

theorem TV.levels (a : TV C R) (b : TV C S₀) (r : Prop) (x : V C u) :
    D C (fun i => Levels (R i) (S₀ i) r (u i)) := by
  have d : D C (fun i => IsLevels (R i) (S₀ i) r (u i)) := by
    let n := Num.norm (V.last C)
    let s := V.last C.up
    let m := Num.norm (V.last C.up.up)
    apply D.and
    · unfold Exact; fo
    apply D.and
    · apply D.allN
      exact mapsD (a.up.stock r n.v) (b.up.stock r n.v) (x.up.rd n.v)
    apply D.allN
    apply D.all
    apply D.imp (a.up.up.legal r n.up.v s)
    apply D.allN
    exact (m.le n.up.up).imp ((b.up.up.up.trim r (sendD x.up.up.up n.up.up s.up) m).eq
      (sendD x.up.up.up m (a.up.up.up.trim r s.up m)))
  exact d.congr fun _ => ⟨fun ⟨p,q,t⟩ => ⟨p,q,t⟩,fun h => ⟨h.sequence,h.maps,h.coherent⟩⟩

theorem TV.whole (a : TV C R) (b : TV C S₀) (r : Prop) (x : V C u) (y : V C v) :
    V C (fun i => TreeGame.whole (R i) (S₀ i) r (u i) (v i)) :=
  let z := V.last C
  let l := (b.up.depth z).s
  drawD (F:=fun i => diagonal (R i) (S₀ i) r (u i) (v i)) (b.turns r (V.const _))
    ((sendD x.up l (a.up.trim r y.up l)).rd z)

theorem TV.lifts (a : TV C R) (b : TV C S₀) (r : Prop) (x : V C u) (y : V C v) :
    D C (fun i => Lifting (R i) (S₀ i) r (u i) (v i)) := by
  let s := V.last C
  let q := V.last C.up
  let p := V.last C.up.up
  apply D.all
  apply D.imp (a.up.legal r (V.const _) s)
  apply D.all
  apply D.imp (b.up.up.path q)
  apply D.imp (obeysD r (a.up.up.whole b.up.up r y.up.up s.up) q (V.const _))
  apply D.ex
  exact (a.up.up.up.path p).and ((obeysD r s.up.up p (V.const _)).and
    ((projectedD x.up.up.up p).eq q.up))

theorem TV.valid (a : TV C R) (b : TV C S₀) (v : V C u) :
    D C (fun i => ValidCode (R i) (S₀ i) (u i)) :=
  let x := IU8111.fstD v
  let y := IU8111.fstD (IU8111.sndD v)
  let w := IU8111.sndD (IU8111.sndD v)
  (v.eq (x.ord (y.ord w))).and ((a.projection b x).and
    ((a.levels b True y).and ((a.levels b False w).and
    ((a.lifts b True x y).and (a.lifts b False x w)))))

end IU8111DC.TreeGame.Challenge
