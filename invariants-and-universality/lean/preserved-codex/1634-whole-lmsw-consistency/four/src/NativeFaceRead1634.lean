import NativeFaceLabel1634

/-! A single reader chosen before the guest. Every packet that responds
gives the same answer, and at least one packet responds. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
open IU1634.Syntax.LMSW
noncomputable section
namespace Face
variable {V : ZFCModel.{0}} {K k m F H A B T U x y z w a b c d : V.obj}

def Plays (V : ZFCModel.{0}) (a b c d v : V.obj) :=
  V.atPair (π₁ V a) (π₀ V (π₀ V b)) v ∨
  V.atPair (π₁ V b) (π₀ V (π₀ V a)) v ∨
  V.atPair (π₁ V c) (arg V (π₀ V a)) v ∨
  V.atPair (π₁ V d) (res V (π₀ V a)) v

def Response (V : ZFCModel.{0}) (read t v : V.obj) :=
  Plays V (V.ev read (π₀ V t)) (V.ev read (arg V t))
    (V.ev read (arg V (π₁ V t))) (V.ev read (res V (π₁ V t))) v

theorem responseDP (V : ZFCModel.{0}) (read : V.obj) : Bin V (Response V read) := by
  unfold Response Plays
  have t := (DF.here (singleC V)).up
  have l := DF.const (bindC (bindC (singleC V))) read
  have a := l.ev (fieldDF V false t)
  have b := l.ev (argDF V t)
  have c := l.ev (argDF V (fieldDF V true t))
  have d := l.ev (resDF V (fieldDF V true t))
  apply DP.either (DP.atPair (fieldDF V true a) (fieldDF V false (fieldDF V false b)) (DF.here _))
  apply DP.either (DP.atPair (fieldDF V true b) (fieldDF V false (fieldDF V false a)) (DF.here _))
  exact (DP.atPair (fieldDF V true c) (argDF V (fieldDF V false a)) (DF.here _)).either
    (DP.atPair (fieldDF V true d) (resDF V (fieldDF V false a)) (DF.here _))

theorem play_quad (V : ZFCModel.{0}) (read a b c d v : V.obj) :
    Response V read (quad V.toSets a b c d) v ↔
      Plays V (V.ev read a) (V.ev read b) (V.ev read c) (V.ev read d) v := by
  simp only [Response,quad,tri,arg,res,π₀_pair,π₁_pair]

theorem four_universal (n : V.Next V.omegaTwo K) (cp : V.CountablePower K) :
    Four V.toSets K := by
  have i := higher (inf_two V) n
  obtain ⟨p⟩ := pack i cp
  obtain ⟨F,f⟩ := ranks (inf_two V) n
  obtain ⟨H,h⟩ := ranks (inf_one V) V.laws.omegaTwo_spec
  obtain ⟨D,dm,answer⟩ := totalize (responseDP V p.read) p.U K
    (inf_sub i _ V.laws.infinity.1.1)
  refine ⟨p.B,p.T,p.U,p.pair,p.triple,p.four,D,dm,?_⟩
  intro G gm
  obtain ⟨A,ma,la⟩ := label p f h gm .first
  obtain ⟨B,mb,lb⟩ := label p f h gm .second
  obtain ⟨C,mc,lc⟩ := label p f h gm .third
  obtain ⟨E,me,le⟩ := label p f h gm .fourth
  refine ⟨A,B,C,E,ma,mb,mc,me,?_⟩
  intro x y z w hx hy hz hw
  have ta := p.tri_mem hy hz hw
  have tb := p.tri_mem hx hz hw
  have tc := p.tri_mem hx hy hw
  have td := p.tri_mem hx hy hz
  obtain ⟨sa,ea,ra⟩ := la _ ta
  obtain ⟨sb,eb,rb⟩ := lb _ tb
  obtain ⟨sc,ec,rc⟩ := lc _ tc
  obtain ⟨sd,ed,rd⟩ := le _ td
  have inputs := p.quad_mem hx hy hz hw
  have labels := p.quad_mem (ma.2 _ ta).1 (mb.2 _ tb).1 (mc.2 _ tc).1 (me.2 _ td).1
  let q := quad V.toSets x y z w
  let u := quad V.toSets (V.app A (tri V.toSets y z w)) (V.app B (tri V.toSets x z w))
    (V.app C (tri V.toSets x y w)) (V.app E (tri V.toSets x y z))
  have response (v) (hv : V.mem v K) : Response V p.read u v ↔ V.atPair G q v := by
    unfold u
    rw [play_quad,ea,eb,ec,ed]
    have s := seat_cover n f h hx hy hz hw
    simp only [Plays,tri,arg,res,π₀_pair,π₁_pair]
    rw [ra,rb,rc,rd]
    simp only [plug,tri,arg,res,π₀_pair,π₁_pair,hx,hy,hz,hw,hv,true_and]
    unfold q
    tauto
  have o := gm.2 _ inputs
  have hit := (response _ o.1).mpr o.2
  have r := answer u labels ⟨_,o.1,hit⟩
  exact map_at gm ((response _ (dm.2 _ labels).1).mp r)

end Face
end
end IU1634.Native
