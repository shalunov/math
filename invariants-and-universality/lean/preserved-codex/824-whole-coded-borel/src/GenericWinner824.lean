import SmallExtension824
import ReadAnyUniform824
import Pointwise824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410 IU11121.Forcing IU11121.Extension
namespace Brief824.Degree
open Game Indexed Approx UnionCode
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : Relative.choice V.toSets)
variable {G : Set V.obj} (g : Generic (coinOrder (V:=V) h z) G)

/-- The real coding an actual winning side and strategy in the extension
is obtained by evaluating a single ground Borel code at the generic real. -/
theorem generic_winner {W E p : V.obj} {r : g.Domain}
    (t : turns V.toSets E) (cp : code V.toSets p)
    (rr : real (extension (coinPresentation (V:=V) h z) g).toSets r)
    (ev : ∀ q, code V.toSets q →
      (event (extension (coinPresentation (V:=V) h z) g).toSets
        (check (coinPresentation (V:=V) h z) g q) r ↔ q ∈ G)) :
    let j := forcing_inner (coinPresentation (V:=V) h z) g
    let N := (extension (coinPresentation (V:=V) h z) g).toSets
    ∃ (k f : V.obj) (F : N.obj) (side : Bool) (U : N.obj),
      represented V.toSets k f ∧ represented N (j.i k) F ∧
      strategy N U ∧ wins N (j.i E) (j.i p) r U side ∧
      (onBit N (N.app F r) (zero j.outside) ↔ side = true) ∧
      describes j.outside (j.i W) (N.app F r) U := by
  intro j N
  have ac : Relative.choice N := (extension (coinPresentation (V:=V) h z) g).laws.choice
  obtain ⟨side,U,s,u,d,rs,b,y⟩ :=
    pointwise j.outside ac ((j.code_iff _).mpr cp) rr (turns_up j t) (j.i W)
  obtain ⟨Y,a,m⟩ := read_any_real h z g rs
  obtain ⟨k,f,c,l,v,_,_⟩ := inner_reader h a
  obtain ⟨F,v'⟩ := j.outside.read_function ((j.code_iff _).mpr c)
  have eq : N.app F r = s := by
    apply j.outside.bit_ext (Word.image v'.1 rr) rs
    intro i ni
    obtain ⟨n,nn,rfl⟩ := j.nat_back ni
    obtain ⟨_,my⟩ := a.1
    have q := read_bits j l v' rr ni
    rw [j.app my nn] at q
    exact q.trans ((ev _ (a.2 _ nn)).trans (m _ nn).symm)
  refine ⟨k,f,F,side,U,v,v',u,d,?_⟩
  rw [eq]
  exact ⟨b,y⟩
end Brief824.Degree
