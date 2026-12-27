import IU11122TotalReader

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

variable {π : V.obj}

/-- T contains the ground certificates, W the paired digit and roster
data, C the single Baire codes, and R the same codes as subsets of omega.
All four have the whole old domain X. -/
def GroundCodes (p X τ Q q F M T J A L W B C π R : V.obj) :=
  GroundFamily fair P p X τ Q q F M T ∧ Lexicon V J A L ∧
    CodeMap V k X J L T W B C ∧ RealGraphs V X C J π R

def JointReadout (p X τ F M T J L W C : V.obj) (Y E bits : (𝓔).obj) :=
  ∀ i, V.mem i X →
    ∃ e s y c r h d f U H Z l ρ,
      V.app T i = stamp V e s y c r h d f U H Z ∧
      V.app W i = V.ordered (V.app C i) (V.ordered l ρ) ∧
      Serialized V k J L s d U Z l ρ (V.app C i) ∧
      ReadsSigned fair P gen p (V.app F i) (V.app M i) d U Z ∧
      gen.name (V.app F i) = (𝓔).app (gen.name τ) (ι i) ∧
      ∃ D stream, BitStream 𝓔 (ι k) (ι J) (ι l) bits D ∧
        Eval 𝓔 bits (ι d) (ι U) (ι Z) stream ∧
        (∀ n, (𝓔).mem n (𝓔).omega →
          Lookup 𝓔 (ι L) ((𝓔).app (ι C) (ι i)) D n ((𝓔).app stream n)) ∧
        Tends 𝓔 (ι L) ((𝓔).ordered ((𝓔).app (ι C) (ι i)) D) (gen.name (V.app M i)) ∧
        (𝓔).mem ((𝓔).ordered ((𝓔).app (ι C) (ι i)) D) Y ∧
        (𝓔).app E ((𝓔).ordered ((𝓔).app (ι C) (ι i)) D) = (𝓔).app (gen.name τ) (ι i)

theorem read_ground_codes (gc : GroundCodes fair P p X τ Q q F M T J A L W B C π R₀)
    (gp : p ∈ G) {Y β S γ E bits : (𝓔).obj} (nb : NamedBits fair P gen bits)
    (jr : JointReader 𝓔 (ι J) (ι L) Y β S γ E) :
    JointReadout fair P gen p X τ F M T J L W C Y E bits := by
  obtain ⟨fam,lx,cm,_⟩ := gc
  intro i mi
  obtain ⟨e,s,y,c,r,h,d,f,U,H,Z,eq,cert,all⟩ := family_member fair P fam mi
  obtain ⟨_,_,sj,_,_,_,_,_,_,_,_,_,_,tab,pack⟩ := open_cert fair P fam.1 cert
  obtain ⟨ca,a,ea⟩ := cm.2.2.2 i mi
  obtain ⟨l,ρ,u,eu,ser⟩ := unpack_coded ca eq
  have uc := (ordered_inj (M := V) (eu.symm.trans ea)).1
  subst u
  obtain ⟨val,signed⟩ := all gen gp
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,l,ρ,eq,eu,ser,signed,val,?_⟩
  obtain ⟨_,_,_,_,norm,_,ps,_,array,stream,arr,edges,ev,_,_,lim,_⟩ := signed
  have same := named_unique fair P gen (F := array) ⟨arr,edges⟩ nb
  subst array
  obtain ⟨D,ds⟩ := make_bits P gen lx.1.1 fair.1 ser.1.1 nb.1.1
  have lk := stream_lookup P gen lx ser ds nb.1.1 sj tab pack ev
  have result := evaluate_signed jr (check_map P gen ser.2.1) ds.1 lk norm lim ps
  rw [check_app P gen cm.2.2.1 mi]
  exact ⟨D,stream,ds,ev,lk,stream_tends lk norm lim,result.1,result.2.trans val⟩

/-- One name for a total signed graph and one positive condition suffice.
Every generic uses the checked alphabet, one actual array and one joint
Borel function, with the original truth and cut statements pointwise.
There is no intersection of exceptional sets over X. -/
theorem joint_graph_reader (hp : Positive V.toSets b μ p) (tot : GraphBelow P p X τ) :
    ∃ Q q F M T J A L W B C π R,
      GroundCodes fair P p X τ Q q F M T J A L W B C π R ∧
      (∃ Y β S γ E, JointReader V J L Y β S γ E) ∧
      ∀ {G : Set V.obj} (g : Generic (randomOrder V.laws fair.2.2.2.1) G), p ∈ G →
        let N := extension P g
        let chk := check P g
        Lexicon N (chk J) (chk A) (chk L) ∧
        ∃ Y β S γ E bits, NamedBits fair P g bits ∧
          JointReader N (chk J) (chk L) Y β S γ E ∧
          JointReadout fair P g p X τ F M T J L W C Y E bits := by
  obtain ⟨Q,q,F,M,T,fam⟩ := family_graph fair P hp tot
  obtain ⟨J,A,L,lx,full⟩ := full_lexicon V
  obtain ⟨W,B,C,cm⟩ := serialize_family fair P fam lx full
  obtain ⟨π,R,rg⟩ := real_graphs lx.1.1 cm
  have gc : GroundCodes fair P p X τ Q q F M T J A L W B C π R := ⟨fam,lx,cm,rg⟩
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,gc,joint_reader lx,?_⟩
  intro G g gp
  have nl := check_lexicon P g lx
  obtain ⟨Y,β,S,γ,E,jr⟩ := joint_reader nl
  obtain ⟨bits,nb⟩ := one_array fair P g
  exact ⟨nl,Y,β,S,γ,E,bits,nb,jr,read_ground_codes fair P g gc gp nb jr⟩

end
end IU11122
