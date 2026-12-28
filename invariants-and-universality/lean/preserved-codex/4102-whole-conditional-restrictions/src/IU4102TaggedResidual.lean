import IU4102MeetTrials
import IU4102GlobalAlternative
import IU4102AllIncidences
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Put the index in a separate stream. A residual section meets every
index cylinder, so no sequence of chosen test lists is required. -/
theorem taggedResidual (H : ZF V) {w a u v : V}
    (hw : omega w) (ad : AD w) (cnt : emb (el a) (el w)) (prod : StreamProduct w u v)
    (P : V → V → Prop) (φ : F) (s : Nat → V)
    (code : ∀ k x, sat φ (push x (push k s)) ↔ P k x)
    (each : ∀ k, k ∈ a → ∃ D, RealTests w D ∧ ∀ x, maps x w w → Passes w D x → P k x) :
    ∃ D, RealTests w D ∧ ∀ x, maps x w w → Passes w D x → ∀ k, k ∈ a → P k x := by
  obtain ⟨f,gf,inj⟩ := cnt
  obtain ⟨z,zw,_⟩ := hw.1.1
  obtain ⟨o,ow,zo⟩ := hw.1.2 z zw
  obtain ⟨X,hX⟩ := graphSpace H w w
  let offset : Nat → Nat := fun | 0 => 0 | 1 => 1 | i+2 => i+9
  obtain ⟨Z,hZ⟩ := sep H X
    (fun r => ∃ n y k x, val u r x ∧ val v r y ∧ val f k n ∧ val y z n ∧ ¬ P k x)
    (ex (ex (ex (ex (both (valF 5 4 0) (both (valF 6 4 2) (both (valF 7 1 3)
      (both (valF 2 8 3) (.imp (reindex offset φ) .bot)))))))))
    (push u (push v (push f (push z s)))) (by
      intro r
      simp only [exS,andS,valS,push,sat,Not]
      refine exists_congr fun n => exists_congr fun y => exists_congr fun k =>
        exists_congr fun x => and_congr Iff.rfl (and_congr Iff.rfl
          (and_congr Iff.rfl (and_congr Iff.rfl (imp_congr ?_ Iff.rfl))))
      exact (reindexSat φ offset _ (push x (push k s)) (by
        intro i
        cases i with
        | zero => rfl
        | succ i => cases i <;> rfl)).trans (code k x))
  rcases windowOrResidual H hw ad Z with ⟨r,l,gr,lw,A,ta,bad⟩|⟨D,td,good⟩
  · obtain ⟨d,dw,ld,od⟩ := jointLength H hw lw ow
    obtain ⟨b,gb,rb,ok⟩ := passInWord H hw ad ta gr dw
    obtain ⟨_,n,y,k,x,bx,by',kn,yn,_⟩ := (hZ b).mp (bad b gb (rb.cut ld) ok)
    obtain ⟨T,tt,read⟩ := each k (typed gf kn).1
    obtain ⟨U,tu,pull⟩ := doubleTests H hw tt prod.openProjection prod.openProjection
    obtain ⟨C,tc,both'⟩ := intersectTests H hw ta tu
    obtain ⟨c,gc,bc,pass⟩ := passInWord H hw ad tc gb dw
    obtain ⟨ac,uc⟩ := (both' c).mp pass
    obtain ⟨_,m,y',j,x',cx,cy,jm,ym,no⟩ := (hZ c).mp (bad c gc ((rb.trans bc).cut ld) ac)
    have yy := ((prod.prefixEq b c x y x' y' d bx by' cx cy dw).mp bc).2
    have mn := unique (typed prod.snd cy).2 ym ((yy z n (od _ (succMem zo))).mp yn)
    subst m
    have jk := inj j k n jm kn
    subst j
    exact (no (read x' (typed prod.fst cx).2 (pull c x' x' cx cx uc).1)).elim
  obtain ⟨T,tt,sections⟩ := prod.sections H hw ad td
  refine ⟨T,tt,?_⟩
  intro x gx pass k ka
  obtain ⟨U,tu,fiber⟩ := sections x gx pass
  obtain ⟨n,kn⟩ := total gf ka
  obtain ⟨b,gb,rb⟩ := constantGraph (A := el w) (B := el w) H
    ⟨w,fun _ => Iff.rfl⟩ (typed gf kn).2
  obtain ⟨y,gy,by',ok⟩ := passInWord H hw ad tu gb ow
  obtain ⟨r,rx,ry⟩ := prod.pair x y gx gy
  have gr := (typed prod.fst rx).1
  have yn := (by' z n (succMem zo)).mp ((rb z n).mpr ⟨zw,rfl⟩)
  exact Classical.byContradiction fun no =>
    good r gr ((fiber r y rx ry).mp ok) ((hZ r).mpr ⟨(hX r).mpr gr,n,y,k,x,rx,ry,kn,yn,no⟩)

#print axioms taggedResidual
end IU4102.Native
