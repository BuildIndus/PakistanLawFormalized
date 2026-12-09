-- shard-weight: 75496 heavy=false
import PkLaw.Basic
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace PkLaw.Gen.Cross6
private theorem appEq {a b c d : List α} (h : a = c) (k : b = d) : a ++ b = c ++ d := h ▸ k ▸ rfl
private theorem splitMissingSection (t : TargetDoc) (a b : List CrossRef) :
  crossMissingSectionFaults t (a ++ b) = crossMissingSectionFaults t a ++ crossMissingSectionFaults t b := PkLaw.filterMap_append _ a b
private theorem splitOmittedSection (t : TargetDoc) (a b : List CrossRef) :
  crossOmittedSectionFaults t (a ++ b) = crossOmittedSectionFaults t a ++ crossOmittedSectionFaults t b := PkLaw.filterMap_append _ a b
private theorem splitMissingSub (t : TargetDoc) (a b : List CrossRef) :
  crossMissingSubFaults t (a ++ b) = crossMissingSubFaults t a ++ crossMissingSubFaults t b := PkLaw.filterMap_append _ a b
private theorem splitOmittedSub (t : TargetDoc) (a b : List CrossRef) :
  crossOmittedSubFaults t (a ++ b) = crossOmittedSubFaults t a ++ crossOmittedSubFaults t b := PkLaw.filterMap_append _ a b
def target_0_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:officer of police", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"def:local fund", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .repealed, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩]⟩]
def target_0 : TargetDoc := ⟨"ACT-I-1871", target_0_sections⟩
def refs_0_0 : List CrossRef := [⟨"ACT-V-1898", "body:4", "ACT-I-1871", "20", "", 18, 0⟩, ⟨"ACT-V-1898", "body:260", "ACT-I-1871", "20", "", 18, 0⟩, ⟨"ORD-XLIV-1961", "sch1:partI/sectionA/6", "ACT-I-1871", "24", "", 22, 0⟩, ⟨"ORD-XLIV-1961", "sch1:partI/sectionA/6", "ACT-I-1871", "26", "", 24, 0⟩, ⟨"ORD-XLIV-1961", "sch1:partI/sectionA/6", "ACT-I-1871", "27", "", 25, 0⟩, ⟨"ACT-XVI-1927", "body:70", "ACT-I-1871", "11", "", 10, 0⟩, ⟨"ACT-XVI-1927", "body:71", "ACT-I-1871", "12", "", 30, 0⟩, ⟨"ACT-IX-1890", "body:125", "ACT-I-1871", "25", "", 23, 0⟩, ⟨"ACT-IX-1890", "body:125", "ACT-I-1871", "11", "", 10, 0⟩, ⟨"ACT-IX-1890", "body:125", "ACT-I-1871", "26", "", 24, 0⟩]
def refs_0 : List CrossRef := refs_0_0
def target_0_missing_sec_expected_0 : List (String × String × String) := [("ACT-XVI-1927", "body:71", "12")]
theorem target_0_missing_sec_0 : crossMissingSectionFaults target_0 refs_0_0 = target_0_missing_sec_expected_0 := by decide +kernel
theorem target_0_missing_sec : crossMissingSectionFaults target_0 refs_0 = target_0_missing_sec_expected_0 := target_0_missing_sec_0
def target_0_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_0_omitted_sec_0 : crossOmittedSectionFaults target_0 refs_0_0 = target_0_omitted_sec_expected_0 := by decide +kernel
theorem target_0_omitted_sec : crossOmittedSectionFaults target_0 refs_0 = target_0_omitted_sec_expected_0 := target_0_omitted_sec_0
def target_0_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_0_missing_sub_0 : crossMissingSubFaults target_0 refs_0_0 = target_0_missing_sub_expected_0 := by decide +kernel
theorem target_0_missing_sub : crossMissingSubFaults target_0 refs_0 = target_0_missing_sub_expected_0 := target_0_missing_sub_0
def target_0_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_0_omitted_sub_0 : crossOmittedSubFaults target_0 refs_0_0 = target_0_omitted_sub_expected_0 := by decide +kernel
theorem target_0_omitted_sub : crossOmittedSubFaults target_0 refs_0 = target_0_omitted_sub_expected_0 := target_0_omitted_sub_0
def target_1_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:adult", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:confession", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .inForce⟩, ⟨"def:Muhsan", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "10", .omitted, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .omitted, []⟩,
   ⟨"body", "14", .omitted, []⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩]
def target_1 : TargetDoc := ⟨"ORD-VII-1979", target_1_sections⟩
def refs_1_0 : List CrossRef := [⟨"ACT-V-1898", "body:203A", "ORD-VII-1979", "5", "", 3, 7⟩, ⟨"ACT-V-1898", "body:203C", "ORD-VII-1979", "5", "", 3, 7⟩]
def refs_1 : List CrossRef := refs_1_0
def target_1_missing_sec_expected_0 : List (String × String × String) := []
theorem target_1_missing_sec_0 : crossMissingSectionFaults target_1 refs_1_0 = target_1_missing_sec_expected_0 := by decide +kernel
theorem target_1_missing_sec : crossMissingSectionFaults target_1 refs_1 = target_1_missing_sec_expected_0 := target_1_missing_sec_0
def target_1_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_1_omitted_sec_0 : crossOmittedSectionFaults target_1 refs_1_0 = target_1_omitted_sec_expected_0 := by decide +kernel
theorem target_1_omitted_sec : crossOmittedSectionFaults target_1 refs_1 = target_1_omitted_sec_expected_0 := target_1_omitted_sec_0
def target_1_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_1_missing_sub_0 : crossMissingSubFaults target_1 refs_1_0 = target_1_missing_sub_expected_0 := by decide +kernel
theorem target_1_missing_sub : crossMissingSubFaults target_1 refs_1 = target_1_missing_sub_expected_0 := target_1_missing_sub_0
def target_1_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_1_omitted_sub_0 : crossOmittedSubFaults target_1 refs_1_0 = target_1_omitted_sub_expected_0 := by decide +kernel
theorem target_1_omitted_sub : crossOmittedSubFaults target_1 refs_1 = target_1_omitted_sub_expected_0 := target_1_omitted_sub_0
def target_2_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/kabair", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .omitted, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .omitted, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩]
def target_2 : TargetDoc := ⟨"ORD-VIII-1979", target_2_sections⟩
def refs_2_0 : List CrossRef := [⟨"ACT-V-1898", "body:203B", "ORD-VIII-1979", "6", "", 17, 0⟩, ⟨"ACT-V-1898", "body:203B", "ORD-VIII-1979", "6", "", 17, 0⟩]
def refs_2 : List CrossRef := refs_2_0
def target_2_missing_sec_expected_0 : List (String × String × String) := [("ACT-V-1898", "body:203B", "6"), ("ACT-V-1898", "body:203B", "6")]
theorem target_2_missing_sec_0 : crossMissingSectionFaults target_2 refs_2_0 = target_2_missing_sec_expected_0 := by decide +kernel
theorem target_2_missing_sec : crossMissingSectionFaults target_2 refs_2 = target_2_missing_sec_expected_0 := target_2_missing_sec_0
def target_2_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_2_omitted_sec_0 : crossOmittedSectionFaults target_2 refs_2_0 = target_2_omitted_sec_expected_0 := by decide +kernel
theorem target_2_omitted_sec : crossOmittedSectionFaults target_2 refs_2 = target_2_omitted_sec_expected_0 := target_2_omitted_sec_0
def target_2_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_2_missing_sub_0 : crossMissingSubFaults target_2 refs_2_0 = target_2_missing_sub_expected_0 := by decide +kernel
theorem target_2_missing_sub : crossMissingSubFaults target_2 refs_2 = target_2_missing_sub_expected_0 := target_2_missing_sub_0
def target_2_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_2_omitted_sub_0 : crossOmittedSubFaults target_2 refs_2_0 = target_2_omitted_sub_expected_0 := by decide +kernel
theorem target_2_omitted_sub : crossOmittedSubFaults target_2 refs_2 = target_2_omitted_sub_expected_0 := target_2_omitted_sub_0
def target_3_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .repealed, []⟩,
   ⟨"body", "4", .inForce, [⟨"def:youthful offender", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Inspector General", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/d", .inForce⟩, ⟨"1/ii/e", .inForce⟩, ⟨"1/ii/f", .inForce⟩, ⟨"1/ii/g", .inForce⟩, ⟨"1/ii/h", .inForce⟩, ⟨"1/ii/i", .inForce⟩, ⟨"1/ii/j", .inForce⟩, ⟨"1/ii/k", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .repealed, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩]
def target_3 : TargetDoc := ⟨"ACT-VIII-1897", target_3_sections⟩
def refs_3_0 : List CrossRef := [⟨"ACT-V-1898", "body:564", "ACT-VIII-1897", "31", "", 30, 7⟩]
def refs_3 : List CrossRef := refs_3_0
def target_3_missing_sec_expected_0 : List (String × String × String) := []
theorem target_3_missing_sec_0 : crossMissingSectionFaults target_3 refs_3_0 = target_3_missing_sec_expected_0 := by decide +kernel
theorem target_3_missing_sec : crossMissingSectionFaults target_3 refs_3 = target_3_missing_sec_expected_0 := target_3_missing_sec_0
def target_3_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_3_omitted_sec_0 : crossOmittedSectionFaults target_3 refs_3_0 = target_3_omitted_sec_expected_0 := by decide +kernel
theorem target_3_omitted_sec : crossOmittedSectionFaults target_3 refs_3 = target_3_omitted_sec_expected_0 := target_3_omitted_sec_0
def target_3_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_3_missing_sub_0 : crossMissingSubFaults target_3 refs_3_0 = target_3_missing_sub_expected_0 := by decide +kernel
theorem target_3_missing_sub : crossMissingSubFaults target_3 refs_3 = target_3_missing_sub_expected_0 := target_3_missing_sub_0
def target_3_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_3_omitted_sub_0 : crossOmittedSubFaults target_3 refs_3_0 = target_3_omitted_sub_expected_0 := by decide +kernel
theorem target_3_omitted_sub : crossOmittedSubFaults target_3 refs_3 = target_3_omitted_sub_expected_0 := target_3_omitted_sub_0
def target_4_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:appointed day", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"def:administered legislation", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:civil servant", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:clearing house", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:committee", .inForce⟩, ⟨"1/i/ia", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:dealing in securities", .inForce⟩, ⟨"1/j/i", .inForce⟩, ⟨"1/j/ii", .inForce⟩, ⟨"1/ja", .inForce⟩, ⟨"def:document", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:employee'", .inForce⟩, ⟨"1/ka", .inForce⟩, ⟨"def:financial services", .inForce⟩, ⟨"1/kb", .inForce⟩, ⟨"def:financial services market", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"1/la", .inForce⟩, ⟨"def:Law of insurance", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:NBFI", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:private sector person", .inForce⟩, ⟨"1/pa", .inForce⟩, ⟨"def:regulated activity", .inForce⟩, ⟨"1/pb", .inForce⟩, ⟨"def:regulated person", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:self regulatory organization", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:specified", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:subordinate legislation", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:systemic risk", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "11A", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iia", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/fa", .inForce⟩, ⟨"4/fb", .inForce⟩, ⟨"4/fc", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/ha", .inForce⟩, ⟨"4/ha/i", .inForce⟩, ⟨"4/ha/ia", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4/ja", .inForce⟩, ⟨"4/jb", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"4/l", .inForce⟩, ⟨"4/m", .inForce⟩, ⟨"4/n", .inForce⟩, ⟨"4/o", .inForce⟩, ⟨"4/p", .inForce⟩, ⟨"4/q", .inForce⟩, ⟨"4/r", .inForce⟩, ⟨"4/s", .inForce⟩, ⟨"4/t", .inForce⟩, ⟨"4/u", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/w", .inForce⟩, ⟨"4/x", .inForce⟩, ⟨"4/y", .inForce⟩, ⟨"4/z", .inForce⟩, ⟨"4/za", .inForce⟩, ⟨"4/zb", .inForce⟩, ⟨"4/zc", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/ba", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/fa", .inForce⟩, ⟨"6/fb", .inForce⟩, ⟨"6/fc", .inForce⟩, ⟨"6/fd", .inForce⟩, ⟨"6/fe", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iia", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def target_4_sections_1 : List Section :=
  [⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/da", .inForce⟩, ⟨"4/db", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "28A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"1A/d", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1B/b", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"1D", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "31A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"body", "32A", .inForce, []⟩,
   ⟨"body", "32B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/a/i", .inForce⟩, ⟨"8/a/ii", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/b/i", .inForce⟩, ⟨"11/b/ii", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "36A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "36D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/h", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/j", .inForce⟩, ⟨"5/k", .inForce⟩, ⟨"5/m", .inForce⟩, ⟨"5/n", .inForce⟩]⟩]
def target_4_sections_2 : List Section :=
  [⟨"body", "36E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "36F", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "36G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "36H", .inForce, [⟨"a", .inForce⟩, ⟨"def:auditor", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:audit firm", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:AOB", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:fund", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:member AOB", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:nominating committee", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"i/iv", .inForce⟩, ⟨"i/v", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"def:public interest company", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:QAB", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:registered audit firm", .inForce⟩, ⟨"def:specified", .inForce⟩]⟩,
   ⟨"body", "36I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "36K", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "36L", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36N", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "36O", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36P", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36Q", .inForce, []⟩,
   ⟨"body", "36R", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36S", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36T", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36U", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "36V", .inForce, []⟩,
   ⟨"body", "36W", .inForce, []⟩,
   ⟨"body", "36X", .inForce, []⟩,
   ⟨"body", "36Y", .inForce, []⟩,
   ⟨"body", "36Z", .inForce, []⟩,
   ⟨"body", "36AA", .inForce, []⟩,
   ⟨"body", "36BB", .inForce, []⟩,
   ⟨"body", "36CC", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "38A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40AA", .inForce, []⟩,
   ⟨"body", "40B", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "41A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "41B", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "42C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "42D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "42E", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"ea", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "43A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩]⟩]
def target_4_sections_3 : List Section :=
  [⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch1", "28", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, []⟩,
   ⟨"sch1", "31", .inForce, []⟩,
   ⟨"sch1", "32", .inForce, []⟩,
   ⟨"sch1", "33", .inForce, []⟩,
   ⟨"sch1", "34", .inForce, []⟩,
   ⟨"sch1", "35", .inForce, []⟩,
   ⟨"sch1", "36", .inForce, []⟩,
   ⟨"sch1", "37", .inForce, []⟩,
   ⟨"sch1", "38", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩]
def target_4_sections : List Section :=
  target_4_sections_0 ++ (target_4_sections_1 ++ (target_4_sections_2 ++ (target_4_sections_3)))
def target_4 : TargetDoc := ⟨"ACT-XLII-1997", target_4_sections⟩
def refs_4_0 : List CrossRef := [⟨"ACT-X-1974", "body:7", "ACT-XLII-1997", "33", "", 38, 10⟩, ⟨"ACT-XIX-2017", "body:255", "ACT-XLII-1997", "2", "1/aa", 1, 3⟩, ⟨"ACT-XIX-2017", "body:258", "ACT-XLII-1997", "41B", "", 81, 2⟩, ⟨"ACT-XIX-2017", "body:476", "ACT-XLII-1997", "38", "", 72, 8⟩, ⟨"ACT-XIX-2017", "body:477", "ACT-XLII-1997", "38", "", 72, 8⟩, ⟨"ACT-XIX-2017", "body:481", "ACT-XLII-1997", "33", "", 38, 10⟩, ⟨"ACT-XIX-2017", "body:482", "ACT-XLII-1997", "37", "", 71, 3⟩, ⟨"ACT-XIX-2017", "body:485", "ACT-XLII-1997", "42B", "", 84, 8⟩, ⟨"ACT-XIX-2017", "body:486", "ACT-XLII-1997", "38", "", 72, 8⟩, ⟨"ACT-XIX-2017", "body:489", "ACT-XLII-1997", "40AA", "", 77, 0⟩, ⟨"ACT-XIX-2017", "body:490", "ACT-XLII-1997", "38", "", 72, 8⟩, ⟨"ORD-L-2000", "body:2", "ACT-XLII-1997", "3", "", 2, 3⟩, ⟨"ACT-XIV-2016", "body:106", "ACT-XLII-1997", "33", "", 38, 10⟩, ⟨"ACT-XIV-2016", "body:107", "ACT-XLII-1997", "33", "", 38, 10⟩, ⟨"ACT-XV-2017", "body:2", "ACT-XLII-1997", "33", "2", 38, 6⟩, ⟨"ACT-XV-2017", "body:2", "ACT-XLII-1997", "3", "", 2, 3⟩, ⟨"ACT-XV-2017", "body:41", "ACT-XLII-1997", "33", "", 38, 10⟩, ⟨"ACT-XV-2017", "body:48", "ACT-XLII-1997", "33", "", 38, 10⟩, ⟨"ACT-XV-2017", "body:49", "ACT-XLII-1997", "33", "", 38, 10⟩, ⟨"ORD-CIII-2002", "body:27", "ACT-XLII-1997", "5", "", 4, 5⟩, ⟨"ACT-XXII-2018-2", "body:2", "ACT-XLII-1997", "3", "", 2, 3⟩, ⟨"ACT-III-2015", "body:2", "ACT-XLII-1997", "3", "", 2, 3⟩, ⟨"ACT-III-2015", "body:2", "ACT-XLII-1997", "2", "h", 1, 66⟩, ⟨"ACT-III-2015", "body:161", "ACT-XLII-1997", "33", "", 38, 10⟩, ⟨"ACT-III-2015", "body:162", "ACT-XLII-1997", "33", "", 38, 10⟩]
def refs_4 : List CrossRef := refs_4_0
def target_4_missing_sec_expected_0 : List (String × String × String) := []
theorem target_4_missing_sec_0 : crossMissingSectionFaults target_4 refs_4_0 = target_4_missing_sec_expected_0 := by decide +kernel
theorem target_4_missing_sec : crossMissingSectionFaults target_4 refs_4 = target_4_missing_sec_expected_0 := target_4_missing_sec_0
def target_4_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_4_omitted_sec_0 : crossOmittedSectionFaults target_4 refs_4_0 = target_4_omitted_sec_expected_0 := by decide +kernel
theorem target_4_omitted_sec : crossOmittedSectionFaults target_4 refs_4 = target_4_omitted_sec_expected_0 := target_4_omitted_sec_0
def target_4_missing_sub_expected_0 : List (String × String × String × String) := [("ACT-III-2015", "body:2", "2", "h")]
theorem target_4_missing_sub_0 : crossMissingSubFaults target_4 refs_4_0 = target_4_missing_sub_expected_0 := by decide +kernel
theorem target_4_missing_sub : crossMissingSubFaults target_4 refs_4 = target_4_missing_sub_expected_0 := target_4_missing_sub_0
def target_4_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_4_omitted_sub_0 : crossOmittedSubFaults target_4 refs_4_0 = target_4_omitted_sub_expected_0 := by decide +kernel
theorem target_4_omitted_sub : crossOmittedSubFaults target_4 refs_4 = target_4_omitted_sub_expected_0 := target_4_omitted_sub_0
def target_5_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "1A", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:advocate", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Bar Council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:common roll", .inForce⟩, ⟨"cc", .omitted⟩, ⟨"d", .inForce⟩, ⟨"da", .inForce⟩, ⟨"def:Islamabad Bar Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:legal practitioner", .inForce⟩, ⟨"ee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Pakistan Bar Council", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Provincial Bar Council", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:revenue office", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:roll", .inForce⟩, ⟨"kk", .inForce⟩, ⟨"def:roll of group of districts", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:subordinate court", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:tout", .inForce⟩, ⟨"m/i", .inForce⟩, ⟨"m/ii", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"o/i", .inForce⟩, ⟨"o/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .omitted⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "5C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "11C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/la", .inForce⟩, ⟨"1/lb", .inForce⟩, ⟨"1/lc", .inForce⟩, ⟨"1/ld", .inForce⟩, ⟨"1/le", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "28A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩]
def target_5_sections_1 : List Section :=
  [⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39A", .inForce, []⟩,
   ⟨"body", "39B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "39C", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "46A", .omitted, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"la", .inForce⟩, ⟨"lb", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"ma", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .omitted⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "59A", .omitted, []⟩,
   ⟨"body", "59B", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "64", .omitted, []⟩,
   ⟨"body", "65", .omitted, []⟩,
   ⟨"body", "66", .omitted, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "69", .omitted, []⟩]
def target_5_sections : List Section :=
  target_5_sections_0 ++ (target_5_sections_1)
def target_5 : TargetDoc := ⟨"ACT-XXXV-1973", target_5_sections⟩
def refs_5_0 : List CrossRef := [⟨"ACT-XIX-2017", "body:2", "ACT-XXXV-1973", "2", "", 2, 36⟩, ⟨"ACT-XXI-1926", "body:2", "ACT-XXXV-1973", "2", "", 2, 36⟩]
def refs_5 : List CrossRef := refs_5_0
def target_5_missing_sec_expected_0 : List (String × String × String) := []
theorem target_5_missing_sec_0 : crossMissingSectionFaults target_5 refs_5_0 = target_5_missing_sec_expected_0 := by decide +kernel
theorem target_5_missing_sec : crossMissingSectionFaults target_5 refs_5 = target_5_missing_sec_expected_0 := target_5_missing_sec_0
def target_5_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_5_omitted_sec_0 : crossOmittedSectionFaults target_5 refs_5_0 = target_5_omitted_sec_expected_0 := by decide +kernel
theorem target_5_omitted_sec : crossOmittedSectionFaults target_5 refs_5 = target_5_omitted_sec_expected_0 := target_5_omitted_sec_0
def target_5_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_5_missing_sub_0 : crossMissingSubFaults target_5 refs_5_0 = target_5_missing_sub_expected_0 := by decide +kernel
theorem target_5_missing_sub : crossMissingSubFaults target_5 refs_5 = target_5_missing_sub_expected_0 := target_5_missing_sub_0
def target_5_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_5_omitted_sub_0 : crossOmittedSubFaults target_5 refs_5_0 = target_5_omitted_sub_expected_0 := by decide +kernel
theorem target_5_omitted_sub : crossOmittedSubFaults target_5 refs_5 = target_5_omitted_sub_expected_0 := target_5_omitted_sub_0
def target_6_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/ab", .inForce⟩, ⟨"def:modaraba", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Modaraba Certificate", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:modaraba company", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Modaraba Fund", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "18A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩]⟩,
   ⟨"body", "41A", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41B", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩]
def target_6 : TargetDoc := ⟨"ORD-XXXI-1980", target_6_sections⟩
def refs_6_0 : List CrossRef := [⟨"ACT-XIX-2017", "body:231", "ORD-XXXI-1980", "14", "", 13, 6⟩]
def refs_6 : List CrossRef := refs_6_0
def target_6_missing_sec_expected_0 : List (String × String × String) := []
theorem target_6_missing_sec_0 : crossMissingSectionFaults target_6 refs_6_0 = target_6_missing_sec_expected_0 := by decide +kernel
theorem target_6_missing_sec : crossMissingSectionFaults target_6 refs_6 = target_6_missing_sec_expected_0 := target_6_missing_sec_0
def target_6_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_6_omitted_sec_0 : crossOmittedSectionFaults target_6 refs_6_0 = target_6_omitted_sec_expected_0 := by decide +kernel
theorem target_6_omitted_sec : crossOmittedSectionFaults target_6 refs_6 = target_6_omitted_sec_expected_0 := target_6_omitted_sec_0
def target_6_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_6_missing_sub_0 : crossMissingSubFaults target_6 refs_6_0 = target_6_missing_sub_expected_0 := by decide +kernel
theorem target_6_missing_sub : crossMissingSubFaults target_6 refs_6 = target_6_missing_sub_expected_0 := target_6_missing_sub_0
def target_6_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_6_omitted_sub_0 : crossOmittedSubFaults target_6 refs_6_0 = target_6_omitted_sub_expected_0 := by decide +kernel
theorem target_6_omitted_sub : crossOmittedSubFaults target_6 refs_6 = target_6_omitted_sub_expected_0 := target_6_omitted_sub_0
def target_7_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:compensation", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:dependent", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:managing agent", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:partial disablement", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:qualified medical practitioner", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:seaman", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:total disablement", .inForce⟩, ⟨"1/ll", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:workman", .inForce⟩, ⟨"1/n/i", .inForce⟩, ⟨"1/n/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/i/a", .inForce⟩, ⟨"1/i/b", .inForce⟩, ⟨"1/i/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10B", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10C", .inForce, []⟩,
   ⟨"body", "10D", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "18A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/ee", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩]⟩,
   ⟨"body", "33", .repealed, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩]
def target_7_sections_1 : List Section :=
  [⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch2", "19", .inForce, []⟩,
   ⟨"sch2", "20", .inForce, []⟩,
   ⟨"sch2", "21", .inForce, []⟩,
   ⟨"sch2", "22", .inForce, []⟩,
   ⟨"sch2", "23", .inForce, []⟩,
   ⟨"sch2", "24", .inForce, []⟩,
   ⟨"sch2", "25", .inForce, []⟩,
   ⟨"sch2", "26", .inForce, []⟩,
   ⟨"sch2", "27", .inForce, []⟩,
   ⟨"sch2", "28", .inForce, []⟩,
   ⟨"sch2", "29", .inForce, []⟩,
   ⟨"sch2", "30", .inForce, []⟩,
   ⟨"sch2", "31", .inForce, []⟩,
   ⟨"sch2", "32", .inForce, []⟩,
   ⟨"sch2", "33", .inForce, []⟩,
   ⟨"sch2", "34", .inForce, []⟩,
   ⟨"sch2", "35", .inForce, []⟩,
   ⟨"sch2", "36", .inForce, []⟩,
   ⟨"sch2", "37", .inForce, []⟩,
   ⟨"sch2", "38", .inForce, []⟩,
   ⟨"sch2", "39", .inForce, []⟩,
   ⟨"sch2", "40", .inForce, []⟩,
   ⟨"sch2", "41", .inForce, []⟩,
   ⟨"sch2", "42", .inForce, []⟩,
   ⟨"sch2", "43", .inForce, []⟩,
   ⟨"sch2", "44", .inForce, []⟩,
   ⟨"sch2", "45", .inForce, []⟩,
   ⟨"sch2", "46", .inForce, []⟩,
   ⟨"sch2", "47", .inForce, []⟩,
   ⟨"sch2", "48", .inForce, []⟩]
def target_7_sections : List Section :=
  target_7_sections_0 ++ (target_7_sections_1)
def target_7 : TargetDoc := ⟨"ACT-VIII-1923", target_7_sections⟩
def refs_7_0 : List CrossRef := [⟨"ACT-XIX-2017", "body:390", "ACT-VIII-1923", "14", "", 17, 8⟩, ⟨"ORD-VI-1968", "sch1:12", "ACT-VIII-1923", "8", "", 7, 10⟩]
def refs_7 : List CrossRef := refs_7_0
def target_7_missing_sec_expected_0 : List (String × String × String) := []
theorem target_7_missing_sec_0 : crossMissingSectionFaults target_7 refs_7_0 = target_7_missing_sec_expected_0 := by decide +kernel
theorem target_7_missing_sec : crossMissingSectionFaults target_7 refs_7 = target_7_missing_sec_expected_0 := target_7_missing_sec_0
def target_7_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_7_omitted_sec_0 : crossOmittedSectionFaults target_7 refs_7_0 = target_7_omitted_sec_expected_0 := by decide +kernel
theorem target_7_omitted_sec : crossOmittedSectionFaults target_7 refs_7 = target_7_omitted_sec_expected_0 := target_7_omitted_sec_0
def target_7_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_7_missing_sub_0 : crossMissingSubFaults target_7 refs_7_0 = target_7_missing_sub_expected_0 := by decide +kernel
theorem target_7_missing_sub : crossMissingSubFaults target_7 refs_7 = target_7_missing_sub_expected_0 := target_7_missing_sub_0
def target_7_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_7_omitted_sub_0 : crossOmittedSubFaults target_7 refs_7_0 = target_7_omitted_sub_expected_0 := by decide +kernel
theorem target_7_omitted_sub : crossOmittedSubFaults target_7 refs_7 = target_7_omitted_sub_expected_0 := target_7_omitted_sub_0
def target_8_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:industrial establishment", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩, ⟨"f/v", .inForce⟩, ⟨"f/vi", .inForce⟩, ⟨"ff", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:Taxation Officer", .inForce⟩, ⟨"ha/i", .inForce⟩, ⟨"ha/ii", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"bb", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11C", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "11D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11F", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩]
def target_8 : TargetDoc := ⟨"ORD-XXXVI-1971", target_8_sections⟩
def refs_8_0 : List CrossRef := [⟨"ACT-XII-1968", "sch1:3", "ORD-XXXVI-1971", "3", "", 2, 4⟩]
def refs_8 : List CrossRef := refs_8_0
def target_8_missing_sec_expected_0 : List (String × String × String) := []
theorem target_8_missing_sec_0 : crossMissingSectionFaults target_8 refs_8_0 = target_8_missing_sec_expected_0 := by decide +kernel
theorem target_8_missing_sec : crossMissingSectionFaults target_8 refs_8 = target_8_missing_sec_expected_0 := target_8_missing_sec_0
def target_8_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_8_omitted_sec_0 : crossOmittedSectionFaults target_8 refs_8_0 = target_8_omitted_sec_expected_0 := by decide +kernel
theorem target_8_omitted_sec : crossOmittedSectionFaults target_8 refs_8 = target_8_omitted_sec_expected_0 := target_8_omitted_sec_0
def target_8_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_8_missing_sub_0 : crossMissingSubFaults target_8 refs_8_0 = target_8_missing_sub_expected_0 := by decide +kernel
theorem target_8_missing_sub : crossMissingSubFaults target_8 refs_8 = target_8_missing_sub_expected_0 := target_8_missing_sub_0
def target_8_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_8_omitted_sub_0 : crossOmittedSubFaults target_8 refs_8_0 = target_8_omitted_sub_expected_0 := by decide +kernel
theorem target_8_omitted_sub : crossOmittedSubFaults target_8 refs_8 = target_8_omitted_sub_expected_0 := target_8_omitted_sub_0
def target_9_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .repealed, []⟩,
   ⟨"body", "16", .inForce, []⟩]
def target_9 : TargetDoc := ⟨"ACT-X-1873", target_9_sections⟩
def refs_9_0 : List CrossRef := [⟨"ORD-XLIV-1961", "body:15", "ACT-X-1873", "8", "", 7, 0⟩, ⟨"ORD-XLIV-1961", "body:15", "ACT-X-1873", "11", "", 10, 0⟩]
def refs_9 : List CrossRef := refs_9_0
def target_9_missing_sec_expected_0 : List (String × String × String) := []
theorem target_9_missing_sec_0 : crossMissingSectionFaults target_9 refs_9_0 = target_9_missing_sec_expected_0 := by decide +kernel
theorem target_9_missing_sec : crossMissingSectionFaults target_9 refs_9 = target_9_missing_sec_expected_0 := target_9_missing_sec_0
def target_9_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_9_omitted_sec_0 : crossOmittedSectionFaults target_9 refs_9_0 = target_9_omitted_sec_expected_0 := by decide +kernel
theorem target_9_omitted_sec : crossOmittedSectionFaults target_9 refs_9 = target_9_omitted_sec_expected_0 := target_9_omitted_sec_0
def target_9_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_9_missing_sub_0 : crossMissingSubFaults target_9 refs_9_0 = target_9_missing_sub_expected_0 := by decide +kernel
theorem target_9_missing_sub : crossMissingSubFaults target_9 refs_9 = target_9_missing_sub_expected_0 := target_9_missing_sub_0
def target_9_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_9_omitted_sub_0 : crossOmittedSubFaults target_9 refs_9_0 = target_9_omitted_sub_expected_0 := by decide +kernel
theorem target_9_omitted_sub : crossOmittedSubFaults target_9 refs_9 = target_9_omitted_sub_expected_0 := target_9_omitted_sub_0
def target_10_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:essential personnel", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Employment Exchanges", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Manager of an Employment Exchange", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "7A", .omitted, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "20A", .omitted, []⟩,
   ⟨"sch1", "20B", .omitted, []⟩,
   ⟨"sch1", "20C", .omitted, []⟩,
   ⟨"sch1", "20D", .omitted, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch1", "28", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, []⟩,
   ⟨"sch1", "31", .inForce, []⟩,
   ⟨"sch1", "32", .inForce, []⟩,
   ⟨"sch1", "33", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "35", .inForce, []⟩,
   ⟨"sch1", "36", .inForce, []⟩,
   ⟨"sch1", "37", .inForce, []⟩,
   ⟨"sch1", "38", .inForce, []⟩,
   ⟨"sch1", "39", .inForce, []⟩,
   ⟨"sch1", "40", .inForce, []⟩,
   ⟨"sch1", "41", .inForce, []⟩,
   ⟨"sch1", "42", .inForce, []⟩,
   ⟨"sch1", "43", .inForce, []⟩,
   ⟨"sch1", "44", .inForce, []⟩,
   ⟨"sch1", "45", .inForce, []⟩,
   ⟨"sch1", "46", .inForce, []⟩,
   ⟨"sch1", "47", .inForce, []⟩,
   ⟨"sch1", "48", .inForce, []⟩,
   ⟨"sch1", "49", .inForce, []⟩,
   ⟨"sch1", "50", .inForce, []⟩,
   ⟨"sch1", "51", .inForce, []⟩,
   ⟨"sch1", "52", .inForce, []⟩,
   ⟨"sch1", "53", .inForce, []⟩,
   ⟨"sch1", "54", .inForce, []⟩,
   ⟨"sch1", "55", .inForce, []⟩,
   ⟨"sch1", "56", .inForce, []⟩,
   ⟨"sch1", "57", .inForce, []⟩,
   ⟨"sch1", "58", .inForce, []⟩,
   ⟨"sch1", "59", .inForce, []⟩,
   ⟨"sch1", "60", .inForce, []⟩,
   ⟨"sch1", "61", .inForce, []⟩,
   ⟨"sch1", "62", .inForce, []⟩,
   ⟨"sch1", "63", .inForce, []⟩,
   ⟨"sch1", "64", .inForce, []⟩,
   ⟨"sch1", "65", .inForce, []⟩,
   ⟨"sch1", "66", .inForce, []⟩,
   ⟨"sch1", "67", .inForce, []⟩,
   ⟨"sch1", "68", .inForce, []⟩,
   ⟨"sch1", "68A", .omitted, []⟩,
   ⟨"sch1", "69", .inForce, []⟩,
   ⟨"sch1", "70", .inForce, []⟩,
   ⟨"sch1", "71", .inForce, []⟩,
   ⟨"sch1", "72", .inForce, []⟩,
   ⟨"sch1", "73", .inForce, []⟩,
   ⟨"sch1", "74", .inForce, []⟩,
   ⟨"sch1", "75", .inForce, []⟩,
   ⟨"sch1", "76", .inForce, []⟩,
   ⟨"sch1", "77", .inForce, []⟩,
   ⟨"sch1", "79", .inForce, []⟩,
   ⟨"sch1", "80", .inForce, []⟩,
   ⟨"sch1", "81", .inForce, []⟩,
   ⟨"sch1", "82", .inForce, []⟩,
   ⟨"sch1", "83", .inForce, []⟩,
   ⟨"sch1", "84", .inForce, []⟩,
   ⟨"sch1", "85", .inForce, []⟩,
   ⟨"sch1", "85A", .omitted, []⟩,
   ⟨"sch1", "85B", .omitted, []⟩,
   ⟨"sch1", "85C", .omitted, []⟩,
   ⟨"sch1", "85D", .omitted, []⟩,
   ⟨"sch1", "85E", .omitted, []⟩,
   ⟨"sch1", "86", .inForce, []⟩,
   ⟨"sch1", "87", .inForce, []⟩,
   ⟨"sch1", "88", .inForce, []⟩,
   ⟨"sch1", "89", .inForce, []⟩,
   ⟨"sch1", "90", .inForce, []⟩,
   ⟨"sch1", "91", .inForce, []⟩,
   ⟨"sch1", "93", .inForce, []⟩,
   ⟨"sch1", "94", .inForce, []⟩,
   ⟨"sch1", "95", .inForce, []⟩,
   ⟨"sch1", "96", .inForce, []⟩,
   ⟨"sch1", "98", .inForce, []⟩,
   ⟨"sch1", "99", .inForce, []⟩,
   ⟨"sch1", "100", .inForce, []⟩,
   ⟨"sch1", "101", .inForce, []⟩,
   ⟨"sch1", "102", .inForce, []⟩,
   ⟨"sch1", "103", .inForce, []⟩,
   ⟨"sch1", "104", .inForce, []⟩,
   ⟨"sch1", "105", .inForce, []⟩,
   ⟨"sch1", "106", .inForce, []⟩,
   ⟨"sch1", "108", .inForce, []⟩,
   ⟨"sch1", "109", .inForce, []⟩,
   ⟨"sch1", "110", .inForce, []⟩,
   ⟨"sch1", "111", .inForce, []⟩,
   ⟨"sch1", "112", .inForce, []⟩,
   ⟨"sch1", "113", .inForce, []⟩,
   ⟨"sch1", "114", .inForce, []⟩,
   ⟨"sch1", "115", .inForce, []⟩,
   ⟨"sch1", "116", .inForce, []⟩,
   ⟨"sch1", "117", .inForce, []⟩,
   ⟨"sch1", "118", .inForce, []⟩,
   ⟨"sch1", "119", .inForce, []⟩,
   ⟨"sch1", "120", .inForce, []⟩,
   ⟨"sch1", "121", .inForce, []⟩,
   ⟨"sch1", "122", .inForce, []⟩,
   ⟨"sch1", "123", .inForce, []⟩,
   ⟨"sch1", "124", .inForce, []⟩,
   ⟨"sch1", "125", .inForce, []⟩,
   ⟨"sch1", "126", .inForce, []⟩,
   ⟨"sch1", "127", .inForce, []⟩,
   ⟨"sch1", "128", .inForce, []⟩,
   ⟨"sch1", "129", .inForce, []⟩,
   ⟨"sch1", "130", .inForce, []⟩,
   ⟨"sch1", "131", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "7", .inForce, []⟩,
   ⟨"sch2", "8", .inForce, []⟩,
   ⟨"sch2", "9", .inForce, []⟩,
   ⟨"sch2", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "11", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "13", .inForce, []⟩,
   ⟨"sch2", "14", .inForce, []⟩,
   ⟨"sch2", "15", .inForce, []⟩,
   ⟨"sch5", "2", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩]
def target_10 : TargetDoc := ⟨"ORD-X-1948", target_10_sections⟩
def refs_10_0 : List CrossRef := [⟨"ORD-XXXII-1965", "body:2", "ORD-X-1948", "2", "a", 1, 0⟩]
def refs_10 : List CrossRef := refs_10_0
def target_10_missing_sec_expected_0 : List (String × String × String) := []
theorem target_10_missing_sec_0 : crossMissingSectionFaults target_10 refs_10_0 = target_10_missing_sec_expected_0 := by decide +kernel
theorem target_10_missing_sec : crossMissingSectionFaults target_10 refs_10 = target_10_missing_sec_expected_0 := target_10_missing_sec_0
def target_10_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_10_omitted_sec_0 : crossOmittedSectionFaults target_10 refs_10_0 = target_10_omitted_sec_expected_0 := by decide +kernel
theorem target_10_omitted_sec : crossOmittedSectionFaults target_10 refs_10 = target_10_omitted_sec_expected_0 := target_10_omitted_sec_0
def target_10_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_10_missing_sub_0 : crossMissingSubFaults target_10 refs_10_0 = target_10_missing_sub_expected_0 := by decide +kernel
theorem target_10_missing_sub : crossMissingSubFaults target_10 refs_10 = target_10_missing_sub_expected_0 := target_10_missing_sub_0
def target_10_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_10_omitted_sub_0 : crossOmittedSubFaults target_10 refs_10_0 = target_10_omitted_sub_expected_0 := by decide +kernel
theorem target_10_omitted_sub : crossOmittedSubFaults target_10 refs_10 = target_10_omitted_sub_expected_0 := target_10_omitted_sub_0
def target_11_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Banking Court", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:customer", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:finance", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"d/vi", .inForce⟩, ⟨"d/vii", .inForce⟩, ⟨"d/viii", .inForce⟩, ⟨"d/ix", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:obligation", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Deputy Commissioner", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:housing finance", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:willful default", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/ii", .inForce⟩, ⟨"8/iii", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/b/iv", .inForce⟩, ⟨"4/b/v", .inForce⟩, ⟨"4/b/vi", .inForce⟩, ⟨"4/b/vii", .inForce⟩, ⟨"4/b/viii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"13/d", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩]⟩,
   ⟨"body", "15A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/b/iv", .inForce⟩, ⟨"4/b/v", .inForce⟩, ⟨"4/b/vi", .inForce⟩, ⟨"4/b/vii", .inForce⟩, ⟨"4/b/viii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"15/c", .inForce⟩, ⟨"15/d", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩]
def target_11_sections_1 : List Section :=
  [⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def target_11_sections : List Section :=
  target_11_sections_0 ++ (target_11_sections_1)
def target_11 : TargetDoc := ⟨"ORD-XLVI-2001", target_11_sections⟩
def refs_11_0 : List CrossRef := [⟨"ACT-XXXII-2016", "body:2", "ORD-XLVI-2001", "2", "a", 1, 0⟩, ⟨"ACT-XXXII-2016", "body:7", "ORD-XLVI-2001", "2", "a", 1, 0⟩, ⟨"ACT-III-2023", "body:2", "ORD-XLVI-2001", "2", "a", 1, 0⟩]
def refs_11 : List CrossRef := refs_11_0
def target_11_missing_sec_expected_0 : List (String × String × String) := []
theorem target_11_missing_sec_0 : crossMissingSectionFaults target_11 refs_11_0 = target_11_missing_sec_expected_0 := by decide +kernel
theorem target_11_missing_sec : crossMissingSectionFaults target_11 refs_11 = target_11_missing_sec_expected_0 := target_11_missing_sec_0
def target_11_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_11_omitted_sec_0 : crossOmittedSectionFaults target_11 refs_11_0 = target_11_omitted_sec_expected_0 := by decide +kernel
theorem target_11_omitted_sec : crossOmittedSectionFaults target_11 refs_11 = target_11_omitted_sec_expected_0 := target_11_omitted_sec_0
def target_11_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_11_missing_sub_0 : crossMissingSubFaults target_11 refs_11_0 = target_11_missing_sub_expected_0 := by decide +kernel
theorem target_11_missing_sub : crossMissingSubFaults target_11 refs_11 = target_11_missing_sub_expected_0 := target_11_missing_sub_0
def target_11_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_11_omitted_sub_0 : crossOmittedSubFaults target_11 refs_11_0 = target_11_omitted_sub_expected_0 := by decide +kernel
theorem target_11_omitted_sub : crossOmittedSubFaults target_11 refs_11 = target_11_omitted_sub_expected_0 := target_11_omitted_sub_0
def target_12_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:arbitration agreement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:award", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:legal representative", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:reference", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "26A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .repealed, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .repealed, []⟩]
def target_12 : TargetDoc := ⟨"ACT-X-1940", target_12_sections⟩
def refs_12_0 : List CrossRef := [⟨"ACT-XXXVIII-1957", "body:6", "ACT-X-1940", "8", "", 7, 5⟩]
def refs_12 : List CrossRef := refs_12_0
def target_12_missing_sec_expected_0 : List (String × String × String) := []
theorem target_12_missing_sec_0 : crossMissingSectionFaults target_12 refs_12_0 = target_12_missing_sec_expected_0 := by decide +kernel
theorem target_12_missing_sec : crossMissingSectionFaults target_12 refs_12 = target_12_missing_sec_expected_0 := target_12_missing_sec_0
def target_12_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_12_omitted_sec_0 : crossOmittedSectionFaults target_12 refs_12_0 = target_12_omitted_sec_expected_0 := by decide +kernel
theorem target_12_omitted_sec : crossOmittedSectionFaults target_12 refs_12 = target_12_omitted_sec_expected_0 := target_12_omitted_sec_0
def target_12_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_12_missing_sub_0 : crossMissingSubFaults target_12 refs_12_0 = target_12_missing_sub_expected_0 := by decide +kernel
theorem target_12_missing_sub : crossMissingSubFaults target_12 refs_12 = target_12_missing_sub_expected_0 := target_12_missing_sub_0
def target_12_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_12_omitted_sub_0 : crossOmittedSubFaults target_12 refs_12_0 = target_12_omitted_sub_expected_0 := by decide +kernel
theorem target_12_omitted_sub : crossOmittedSubFaults target_12 refs_12 = target_12_omitted_sub_expected_0 := target_12_omitted_sub_0
def target_13_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:accident", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:ferry", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:inland water", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:one kilogram", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:pass", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:railway", .inForce⟩, ⟨"m/i", .inForce⟩, ⟨"m/ii", .inForce⟩, ⟨"m/iii", .inForce⟩, ⟨"m/iv", .inForce⟩, ⟨"m/v", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:railway administration", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:railway employee", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:rate", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rolling-stock", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:terminals", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:through traffic", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:ticket", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:traffic", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:tramway", .inForce⟩]⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .omitted, []⟩,
   ⟨"body", "22", .omitted, []⟩,
   ⟨"body", "23", .omitted, []⟩,
   ⟨"body", "24", .omitted, []⟩,
   ⟨"body", "25", .omitted, []⟩,
   ⟨"body", "26", .repealed, []⟩,
   ⟨"body", "27", .repealed, []⟩,
   ⟨"body", "28", .repealed, []⟩,
   ⟨"body", "29", .repealed, []⟩,
   ⟨"body", "30", .repealed, []⟩,
   ⟨"body", "31", .repealed, []⟩,
   ⟨"body", "32", .repealed, []⟩,
   ⟨"body", "33", .repealed, []⟩,
   ⟨"body", "34", .repealed, []⟩,
   ⟨"body", "35", .repealed, []⟩,
   ⟨"body", "36", .repealed, []⟩,
   ⟨"body", "37", .repealed, []⟩,
   ⟨"body", "38", .repealed, []⟩,
   ⟨"body", "39", .repealed, []⟩,
   ⟨"body", "40", .repealed, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .omitted, []⟩,
   ⟨"body", "43", .omitted, []⟩,
   ⟨"body", "44", .omitted, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "46A", .omitted, []⟩,
   ⟨"body", "46B", .omitted, []⟩,
   ⟨"body", "47", .omitted, []⟩,
   ⟨"body", "48", .omitted, []⟩,
   ⟨"body", "49", .omitted, []⟩,
   ⟨"body", "50", .omitted, []⟩,
   ⟨"body", "51", .omitted, []⟩,
   ⟨"body", "52", .omitted, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .repealed, []⟩,
   ⟨"body", "82", .omitted, []⟩,
   ⟨"body", "82A", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩]
def target_13_sections_1 : List Section :=
  [⟨"body", "84", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .omitted, []⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .omitted, []⟩,
   ⟨"body", "91", .omitted, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "113A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, []⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, []⟩,
   ⟨"body", "120", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, []⟩,
   ⟨"body", "124", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "126", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, []⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, []⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "130A", .inForce, []⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "131A", .inForce, []⟩,
   ⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, []⟩,
   ⟨"body", "133A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "136", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, [⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .repealed, []⟩,
   ⟨"body", "140", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "144", .omitted, []⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, []⟩,
   ⟨"body", "148", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "149", .repealed, []⟩,
   ⟨"body", "150", .repealed, []⟩]
def target_13_sections : List Section :=
  target_13_sections_0 ++ (target_13_sections_1)
def target_13 : TargetDoc := ⟨"ACT-IX-1890", target_13_sections⟩
def refs_13_0 : List CrossRef := [⟨"ACT-III-1923", "body:5", "ACT-IX-1890", "141", "", 149, 3⟩, ⟨"ACT-IX-1910", "body:29A", "ACT-IX-1890", "3", "", 2, 49⟩, ⟨"ORD-VI-1968", "body:2", "ACT-IX-1890", "3", "4", 2, 49⟩, ⟨"ACT-IV-1936", "body:2", "ACT-IX-1890", "3", "6", 2, 49⟩, ⟨"ACT-IV-1936", "body:7", "ACT-IX-1890", "47", "2", 50, 0⟩, ⟨"ACT-XXX-1934", "body:10", "ACT-IX-1890", "3", "", 2, 49⟩, ⟨"ACT-XXV-1941", "body:2", "ACT-IX-1890", "3", "6", 2, 49⟩, ⟨"ACT-X-1992", "sch1:3", "ACT-IX-1890", "126", "", 131, 6⟩, ⟨"ACT-X-1992", "sch1:3", "ACT-IX-1890", "127", "", 132, 0⟩, ⟨"ACT-X-1992", "sch1:3", "ACT-IX-1890", "128", "", 133, 0⟩, ⟨"ACT-II-1901", "body:2", "ACT-IX-1890", "3", "", 2, 49⟩, ⟨"ACT-II-1901", "body:2", "ACT-IX-1890", "51", "", 54, 0⟩, ⟨"ACT-VIII-1923", "body:2", "ACT-IX-1890", "3", "", 2, 49⟩]
def refs_13 : List CrossRef := refs_13_0
def target_13_missing_sec_expected_0 : List (String × String × String) := []
theorem target_13_missing_sec_0 : crossMissingSectionFaults target_13 refs_13_0 = target_13_missing_sec_expected_0 := by decide +kernel
theorem target_13_missing_sec : crossMissingSectionFaults target_13 refs_13 = target_13_missing_sec_expected_0 := target_13_missing_sec_0
def target_13_omitted_sec_expected_0 : List (String × String × String) := [("ACT-IV-1936", "body:7", "47"), ("ACT-II-1901", "body:2", "51")]
theorem target_13_omitted_sec_0 : crossOmittedSectionFaults target_13 refs_13_0 = target_13_omitted_sec_expected_0 := by decide +kernel
theorem target_13_omitted_sec : crossOmittedSectionFaults target_13 refs_13 = target_13_omitted_sec_expected_0 := target_13_omitted_sec_0
def target_13_missing_sub_expected_0 : List (String × String × String × String) := [("ORD-VI-1968", "body:2", "3", "4"), ("ACT-IV-1936", "body:2", "3", "6"), ("ACT-XXV-1941", "body:2", "3", "6")]
theorem target_13_missing_sub_0 : crossMissingSubFaults target_13 refs_13_0 = target_13_missing_sub_expected_0 := by decide +kernel
theorem target_13_missing_sub : crossMissingSubFaults target_13 refs_13 = target_13_missing_sub_expected_0 := target_13_missing_sub_0
def target_13_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_13_omitted_sub_0 : crossOmittedSubFaults target_13 refs_13_0 = target_13_omitted_sub_expected_0 := by decide +kernel
theorem target_13_omitted_sub : crossOmittedSubFaults target_13 refs_13 = target_13_omitted_sub_expected_0 := target_13_omitted_sub_0
def target_14_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:Anglican", .inForce⟩, ⟨"def:Church of Scotland", .inForce⟩, ⟨"def:Roman Catholic", .inForce⟩, ⟨"def:Church", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"def:Christians", .inForce⟩, ⟨"def:Native Christians", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "43", .omitted, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .omitted, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .omitted, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .omitted, []⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .omitted, []⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"sch1", "0", .inForce, []⟩]
def target_14 : TargetDoc := ⟨"ACT-XV-1872", target_14_sections⟩
def refs_14_0 : List CrossRef := [⟨"ACT-VII-1870", "body:19", "ACT-XV-1872", "45", "", 44, 0⟩, ⟨"ACT-VII-1870", "body:19", "ACT-XV-1872", "48", "", 47, 0⟩]
def refs_14 : List CrossRef := refs_14_0
def target_14_missing_sec_expected_0 : List (String × String × String) := []
theorem target_14_missing_sec_0 : crossMissingSectionFaults target_14 refs_14_0 = target_14_missing_sec_expected_0 := by decide +kernel
theorem target_14_missing_sec : crossMissingSectionFaults target_14 refs_14 = target_14_missing_sec_expected_0 := target_14_missing_sec_0
def target_14_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_14_omitted_sec_0 : crossOmittedSectionFaults target_14 refs_14_0 = target_14_omitted_sec_expected_0 := by decide +kernel
theorem target_14_omitted_sec : crossOmittedSectionFaults target_14 refs_14 = target_14_omitted_sec_expected_0 := target_14_omitted_sec_0
def target_14_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_14_missing_sub_0 : crossMissingSubFaults target_14 refs_14_0 = target_14_missing_sub_expected_0 := by decide +kernel
theorem target_14_missing_sub : crossMissingSubFaults target_14 refs_14 = target_14_missing_sub_expected_0 := target_14_missing_sub_0
def target_14_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_14_omitted_sub_0 : crossOmittedSubFaults target_14 refs_14_0 = target_14_omitted_sub_expected_0 := by decide +kernel
theorem target_14_omitted_sub : crossOmittedSubFaults target_14 refs_14 = target_14_omitted_sub_expected_0 := target_14_omitted_sub_0
def target_15_sections : List Section :=
  []
def target_15 : TargetDoc := ⟨"ACT-I-1944", target_15_sections⟩
def refs_15_0 : List CrossRef := [⟨"ACT-VII-1870", "sch2:11", "ACT-I-1944", "35", "", 0, 0⟩]
def refs_15 : List CrossRef := refs_15_0
def target_15_missing_sec_expected_0 : List (String × String × String) := [("ACT-VII-1870", "sch2:11", "35")]
theorem target_15_missing_sec_0 : crossMissingSectionFaults target_15 refs_15_0 = target_15_missing_sec_expected_0 := by decide +kernel
theorem target_15_missing_sec : crossMissingSectionFaults target_15 refs_15 = target_15_missing_sec_expected_0 := target_15_missing_sec_0
def target_15_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_15_omitted_sec_0 : crossOmittedSectionFaults target_15 refs_15_0 = target_15_omitted_sec_expected_0 := by decide +kernel
theorem target_15_omitted_sec : crossOmittedSectionFaults target_15 refs_15 = target_15_omitted_sec_expected_0 := target_15_omitted_sec_0
def target_15_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_15_missing_sub_0 : crossMissingSubFaults target_15 refs_15_0 = target_15_missing_sub_expected_0 := by decide +kernel
theorem target_15_missing_sub : crossMissingSubFaults target_15 refs_15 = target_15_missing_sub_expected_0 := target_15_missing_sub_0
def target_15_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_15_omitted_sub_0 : crossOmittedSubFaults target_15 refs_15_0 = target_15_omitted_sub_expected_0 := by decide +kernel
theorem target_15_omitted_sub : crossOmittedSubFaults target_15 refs_15 = target_15_omitted_sub_expected_0 := target_15_omitted_sub_0
def target_16_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Agreement on Trade Facilitation", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Board of Directors", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:electronic", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:electronic document", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:electronic signature", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Governing Council", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:information", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:lead agency", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:memorandum of understanding", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:operating entity", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Pakistan single window", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:registration", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:risk management system", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:secretariat", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:secretary to the Governing Council", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:selectivity criteria", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:system", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:trade bodies", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:trade controls", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"def:un-authorised access", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"10/d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch1", "28", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, []⟩,
   ⟨"sch1", "31", .inForce, []⟩,
   ⟨"sch1", "32", .inForce, []⟩,
   ⟨"sch1", "33", .inForce, []⟩,
   ⟨"sch1", "34", .inForce, []⟩,
   ⟨"sch1", "35", .inForce, []⟩,
   ⟨"sch1", "36", .inForce, []⟩,
   ⟨"sch1", "37", .inForce, []⟩,
   ⟨"sch1", "38", .inForce, []⟩,
   ⟨"sch1", "39", .inForce, []⟩,
   ⟨"sch1", "40", .inForce, []⟩,
   ⟨"sch1", "41", .inForce, []⟩,
   ⟨"sch1", "42", .inForce, []⟩,
   ⟨"sch1", "43", .inForce, []⟩,
   ⟨"sch1", "44", .inForce, []⟩,
   ⟨"sch1", "45", .inForce, []⟩,
   ⟨"sch1", "46", .inForce, []⟩,
   ⟨"sch1", "47", .inForce, []⟩,
   ⟨"sch1", "48", .inForce, []⟩,
   ⟨"sch1", "49", .inForce, []⟩,
   ⟨"sch1", "50", .inForce, []⟩,
   ⟨"sch1", "51", .inForce, []⟩,
   ⟨"sch1", "52", .inForce, []⟩,
   ⟨"sch1", "53", .inForce, []⟩,
   ⟨"sch1", "54", .inForce, []⟩,
   ⟨"sch1", "55", .inForce, []⟩,
   ⟨"sch1", "56", .inForce, []⟩,
   ⟨"sch1", "57", .inForce, []⟩,
   ⟨"sch1", "58", .inForce, []⟩,
   ⟨"sch1", "59", .inForce, []⟩,
   ⟨"sch1", "60", .inForce, []⟩,
   ⟨"sch1", "61", .inForce, []⟩,
   ⟨"sch1", "62", .inForce, []⟩,
   ⟨"sch1", "63", .inForce, []⟩,
   ⟨"sch1", "64", .inForce, []⟩,
   ⟨"sch1", "65", .inForce, []⟩,
   ⟨"sch1", "66", .inForce, []⟩,
   ⟨"sch1", "67", .inForce, []⟩,
   ⟨"sch1", "68", .inForce, []⟩,
   ⟨"sch1", "69", .inForce, []⟩,
   ⟨"sch1", "70", .inForce, []⟩,
   ⟨"sch1", "71", .inForce, []⟩,
   ⟨"sch1", "72", .inForce, []⟩,
   ⟨"sch1", "73", .inForce, []⟩,
   ⟨"sch1", "74", .inForce, []⟩]
def target_16 : TargetDoc := ⟨"ACT-III-2021", target_16_sections⟩
def refs_16_0 : List CrossRef := [⟨"ACT-IV-1969", "body:2", "ACT-III-2021", "2", "1/n", 1, 27⟩, ⟨"ACT-IV-1969", "body:2", "ACT-III-2021", "2", "1/m", 1, 25⟩, ⟨"ACT-IV-1969", "body:2", "ACT-III-2021", "2", "1/x", 1, 46⟩, ⟨"ACT-IV-1969", "body:2", "ACT-III-2021", "2", "1/y", 1, 48⟩]
def refs_16 : List CrossRef := refs_16_0
def target_16_missing_sec_expected_0 : List (String × String × String) := []
theorem target_16_missing_sec_0 : crossMissingSectionFaults target_16 refs_16_0 = target_16_missing_sec_expected_0 := by decide +kernel
theorem target_16_missing_sec : crossMissingSectionFaults target_16 refs_16 = target_16_missing_sec_expected_0 := target_16_missing_sec_0
def target_16_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_16_omitted_sec_0 : crossOmittedSectionFaults target_16 refs_16_0 = target_16_omitted_sec_expected_0 := by decide +kernel
theorem target_16_omitted_sec : crossOmittedSectionFaults target_16 refs_16 = target_16_omitted_sec_expected_0 := target_16_omitted_sec_0
def target_16_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_16_missing_sub_0 : crossMissingSubFaults target_16 refs_16_0 = target_16_missing_sub_expected_0 := by decide +kernel
theorem target_16_missing_sub : crossMissingSubFaults target_16 refs_16 = target_16_missing_sub_expected_0 := target_16_missing_sub_0
def target_16_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_16_omitted_sub_0 : crossOmittedSubFaults target_16 refs_16_0 = target_16_omitted_sub_expected_0 := by decide +kernel
theorem target_16_omitted_sub : crossOmittedSubFaults target_16 refs_16 = target_16_omitted_sub_expected_0 := target_16_omitted_sub_0
def target_17_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:petroleum", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:petroleum class A", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"def:petroleum class B", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:petroleum class C", .inForce⟩, ⟨"bc", .inForce⟩, ⟨"def:excluded petroleum", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:to transport", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:motor conveyance", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:illegal sale of petroleum", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:oil marketing company", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"kk", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3C", .inForce⟩, ⟨"3D", .inForce⟩, ⟨"3E", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩]
def target_17 : TargetDoc := ⟨"ACT-XXX-1934", target_17_sections⟩
def refs_17_0 : List CrossRef := [⟨"ACT-V-1953", "body:2", "ACT-XXX-1934", "2", "a", 1, 0⟩, ⟨"ORD-LIX-1959", "body:2", "ACT-XXX-1934", "2", "b", 1, 2⟩]
def refs_17 : List CrossRef := refs_17_0
def target_17_missing_sec_expected_0 : List (String × String × String) := []
theorem target_17_missing_sec_0 : crossMissingSectionFaults target_17 refs_17_0 = target_17_missing_sec_expected_0 := by decide +kernel
theorem target_17_missing_sec : crossMissingSectionFaults target_17 refs_17 = target_17_missing_sec_expected_0 := target_17_missing_sec_0
def target_17_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_17_omitted_sec_0 : crossOmittedSectionFaults target_17 refs_17_0 = target_17_omitted_sec_expected_0 := by decide +kernel
theorem target_17_omitted_sec : crossOmittedSectionFaults target_17 refs_17 = target_17_omitted_sec_expected_0 := target_17_omitted_sec_0
def target_17_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_17_missing_sub_0 : crossMissingSubFaults target_17 refs_17_0 = target_17_missing_sub_expected_0 := by decide +kernel
theorem target_17_missing_sub : crossMissingSubFaults target_17 refs_17 = target_17_missing_sub_expected_0 := target_17_missing_sub_0
def target_17_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_17_omitted_sub_0 : crossOmittedSubFaults target_17 refs_17_0 = target_17_omitted_sub_expected_0 := by decide +kernel
theorem target_17_omitted_sub : crossOmittedSubFaults target_17 refs_17 = target_17_omitted_sub_expected_0 := target_17_omitted_sub_0
def target_18_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:addition", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:book", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"def:co-operative society", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:District Court", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:endorsed", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:immoveable property", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:lease", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:moveable property", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:representative", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .repealed, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .repealed, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1/ba", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "56", .repealed, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def target_18_sections_1 : List Section :=
  [⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "70A", .inForce, []⟩,
   ⟨"body", "70B", .inForce, [⟨"def:Photo Registrar", .inForce⟩]⟩,
   ⟨"body", "70C", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "70D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "70E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/g/i", .inForce⟩, ⟨"3/g/ii", .inForce⟩]⟩,
   ⟨"body", "70F", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .repealed, []⟩,
   ⟨"body", "93", .repealed, []⟩]
def target_18_sections : List Section :=
  target_18_sections_0 ++ (target_18_sections_1)
def target_18 : TargetDoc := ⟨"ACT-XVI-1908", target_18_sections⟩
def refs_18_0 : List CrossRef := [⟨"ACT-XVII-1879", "body:10A", "ACT-XVI-1908", "49", "", 50, 2⟩, ⟨"ACT-XXXV-2022", "sch3:1", "ACT-XVI-1908", "78", "", 85, 11⟩, ⟨"ACT-IV-1882", "body:3", "ACT-XVI-1908", "30", "2", 30, 1⟩]
def refs_18 : List CrossRef := refs_18_0
def target_18_missing_sec_expected_0 : List (String × String × String) := []
theorem target_18_missing_sec_0 : crossMissingSectionFaults target_18 refs_18_0 = target_18_missing_sec_expected_0 := by decide +kernel
theorem target_18_missing_sec : crossMissingSectionFaults target_18 refs_18 = target_18_missing_sec_expected_0 := target_18_missing_sec_0
def target_18_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_18_omitted_sec_0 : crossOmittedSectionFaults target_18 refs_18_0 = target_18_omitted_sec_expected_0 := by decide +kernel
theorem target_18_omitted_sec : crossOmittedSectionFaults target_18 refs_18 = target_18_omitted_sec_expected_0 := target_18_omitted_sec_0
def target_18_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_18_missing_sub_0 : crossMissingSubFaults target_18 refs_18_0 = target_18_missing_sub_expected_0 := by decide +kernel
theorem target_18_missing_sub : crossMissingSubFaults target_18 refs_18 = target_18_missing_sub_expected_0 := target_18_missing_sub_0
def target_18_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_18_omitted_sub_0 : crossOmittedSubFaults target_18 refs_18_0 = target_18_omitted_sub_expected_0 := by decide +kernel
theorem target_18_omitted_sub : crossOmittedSubFaults target_18 refs_18 = target_18_omitted_sub_expected_0 := target_18_omitted_sub_0
def target_19_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:auditor", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Banking Companies Ordinance", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:customer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:deposit", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:depositor", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:license", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:microfinance institution", .inForce⟩, ⟨"i/ia", .inForce⟩, ⟨"def:microfinance bank", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:microfinance services", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:poor persons", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:specified area", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:State Bank", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22D", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "26A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"2", .inForce⟩]⟩]
def target_19 : TargetDoc := ⟨"ORD-LV-2001", target_19_sections⟩
def refs_19_0 : List CrossRef := [⟨"ACT-XXXVII-2016", "body:5A", "ORD-LV-2001", "2", "", 1, 30⟩]
def refs_19 : List CrossRef := refs_19_0
def target_19_missing_sec_expected_0 : List (String × String × String) := []
theorem target_19_missing_sec_0 : crossMissingSectionFaults target_19 refs_19_0 = target_19_missing_sec_expected_0 := by decide +kernel
theorem target_19_missing_sec : crossMissingSectionFaults target_19 refs_19 = target_19_missing_sec_expected_0 := target_19_missing_sec_0
def target_19_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_19_omitted_sec_0 : crossOmittedSectionFaults target_19 refs_19_0 = target_19_omitted_sec_expected_0 := by decide +kernel
theorem target_19_omitted_sec : crossOmittedSectionFaults target_19 refs_19 = target_19_omitted_sec_expected_0 := target_19_omitted_sec_0
def target_19_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_19_missing_sub_0 : crossMissingSubFaults target_19 refs_19_0 = target_19_missing_sub_expected_0 := by decide +kernel
theorem target_19_missing_sub : crossMissingSubFaults target_19 refs_19 = target_19_missing_sub_expected_0 := target_19_missing_sub_0
def target_19_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_19_omitted_sub_0 : crossOmittedSubFaults target_19 refs_19_0 = target_19_omitted_sub_expected_0 := by decide +kernel
theorem target_19_omitted_sub : crossOmittedSubFaults target_19 refs_19 = target_19_omitted_sub_expected_0 := target_19_omitted_sub_0
def target_20_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"def:bank", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:commencing day", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"4A", .inForce⟩, ⟨"def:loans and advances", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:State Bank", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5/iv", .inForce⟩, ⟨"5/v", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩, ⟨"12/c", .inForce⟩, ⟨"12/d", .inForce⟩, ⟨"12/e", .inForce⟩, ⟨"12/f", .inForce⟩, ⟨"12/g", .inForce⟩, ⟨"12/h", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"i", .omitted⟩, ⟨"ii", .omitted⟩, ⟨"iii", .omitted⟩, ⟨"iv", .omitted⟩, ⟨"v", .omitted⟩, ⟨"vi", .omitted⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .omitted, []⟩]
def target_20 : TargetDoc := ⟨"ACT-XIX-1974", target_20_sections⟩
def refs_20_0 : List CrossRef := [⟨"ACT-XXXVII-2016", "body:39", "ACT-XIX-1974", "5", "4", 4, 4⟩, ⟨"ACT-XXXIII-1956", "body:46A", "ACT-XIX-1974", "9", "", 11, 8⟩]
def refs_20 : List CrossRef := refs_20_0
def target_20_missing_sec_expected_0 : List (String × String × String) := []
theorem target_20_missing_sec_0 : crossMissingSectionFaults target_20 refs_20_0 = target_20_missing_sec_expected_0 := by decide +kernel
theorem target_20_missing_sec : crossMissingSectionFaults target_20 refs_20 = target_20_missing_sec_expected_0 := target_20_missing_sec_0
def target_20_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_20_omitted_sec_0 : crossOmittedSectionFaults target_20 refs_20_0 = target_20_omitted_sec_expected_0 := by decide +kernel
theorem target_20_omitted_sec : crossOmittedSectionFaults target_20 refs_20 = target_20_omitted_sec_expected_0 := target_20_omitted_sec_0
def target_20_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_20_missing_sub_0 : crossMissingSubFaults target_20 refs_20_0 = target_20_missing_sub_expected_0 := by decide +kernel
theorem target_20_missing_sub : crossMissingSubFaults target_20 refs_20 = target_20_missing_sub_expected_0 := target_20_missing_sub_0
def target_20_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_20_omitted_sub_0 : crossOmittedSubFaults target_20 refs_20_0 = target_20_omitted_sub_expected_0 := by decide +kernel
theorem target_20_omitted_sub : crossOmittedSubFaults target_20 refs_20 = target_20_omitted_sub_expected_0 := target_20_omitted_sub_0
def target_21_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .omitted⟩, ⟨"c", .inForce⟩, ⟨"def:Central Board of Revenue", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:employees", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:fiscal laws", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:human resource policy", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:incentive", .inForce⟩, ⟨"ha/i", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"ja", .inForce⟩, ⟨"def:Policy Board", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"ka", .inForce⟩, ⟨"def:reward", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:regulations", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"prov", .inForce⟩]⟩]
def target_21 : TargetDoc := ⟨"ACT-IV-2007", target_21_sections⟩
def refs_21_0 : List CrossRef := [⟨"ACT-XIX-2025", "body:2", "ACT-IV-2007", "8", "", 7, 0⟩, ⟨"ORD-XLIX-2001", "body:2", "ACT-IV-2007", "8", "", 7, 0⟩]
def refs_21 : List CrossRef := refs_21_0
def target_21_missing_sec_expected_0 : List (String × String × String) := []
theorem target_21_missing_sec_0 : crossMissingSectionFaults target_21 refs_21_0 = target_21_missing_sec_expected_0 := by decide +kernel
theorem target_21_missing_sec : crossMissingSectionFaults target_21 refs_21 = target_21_missing_sec_expected_0 := target_21_missing_sec_0
def target_21_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_21_omitted_sec_0 : crossOmittedSectionFaults target_21 refs_21_0 = target_21_omitted_sec_expected_0 := by decide +kernel
theorem target_21_omitted_sec : crossOmittedSectionFaults target_21 refs_21 = target_21_omitted_sec_expected_0 := target_21_omitted_sec_0
def target_21_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_21_missing_sub_0 : crossMissingSubFaults target_21 refs_21_0 = target_21_missing_sub_expected_0 := by decide +kernel
theorem target_21_missing_sub : crossMissingSubFaults target_21 refs_21 = target_21_missing_sub_expected_0 := target_21_missing_sub_0
def target_21_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_21_omitted_sub_0 : crossOmittedSubFaults target_21 refs_21_0 = target_21_omitted_sub_expected_0 := by decide +kernel
theorem target_21_omitted_sub : crossOmittedSubFaults target_21 refs_21 = target_21_omitted_sub_expected_0 := target_21_omitted_sub_0
def target_22_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:obligation", .inForce⟩, ⟨"def:trust", .inForce⟩, ⟨"def:trustee", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:settlement", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c/i", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"j", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .omitted, []⟩,
   ⟨"body", "46", .omitted, []⟩,
   ⟨"body", "47", .omitted, []⟩,
   ⟨"body", "48", .omitted, []⟩,
   ⟨"body", "49", .omitted, []⟩,
   ⟨"body", "50", .omitted, []⟩,
   ⟨"body", "51", .omitted, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩, ⟨"z", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩]
def target_22 : TargetDoc := ⟨"ACT-I-1877", target_22_sections⟩
def refs_22_0 : List CrossRef := [⟨"ACT-V-1882", "body:35", "ACT-I-1877", "52", "", 52, 0⟩, ⟨"ACT-V-1882", "body:35", "ACT-I-1877", "57", "", 57, 6⟩, ⟨"ACT-IX-1908", "sch1:partIII/3", "ACT-I-1877", "9", "", 8, 1⟩, ⟨"ACT-XVI-1908", "body:50", "ACT-I-1877", "27", "b", 26, 1⟩]
def refs_22 : List CrossRef := refs_22_0
def target_22_missing_sec_expected_0 : List (String × String × String) := []
theorem target_22_missing_sec_0 : crossMissingSectionFaults target_22 refs_22_0 = target_22_missing_sec_expected_0 := by decide +kernel
theorem target_22_missing_sec : crossMissingSectionFaults target_22 refs_22 = target_22_missing_sec_expected_0 := target_22_missing_sec_0
def target_22_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_22_omitted_sec_0 : crossOmittedSectionFaults target_22 refs_22_0 = target_22_omitted_sec_expected_0 := by decide +kernel
theorem target_22_omitted_sec : crossOmittedSectionFaults target_22 refs_22 = target_22_omitted_sec_expected_0 := target_22_omitted_sec_0
def target_22_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_22_missing_sub_0 : crossMissingSubFaults target_22 refs_22_0 = target_22_missing_sub_expected_0 := by decide +kernel
theorem target_22_missing_sub : crossMissingSubFaults target_22 refs_22 = target_22_missing_sub_expected_0 := target_22_missing_sub_0
def target_22_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_22_omitted_sub_0 : crossOmittedSubFaults target_22 refs_22_0 = target_22_omitted_sub_expected_0 := by decide +kernel
theorem target_22_omitted_sub : crossOmittedSubFaults target_22 refs_22 = target_22_omitted_sub_expected_0 := target_22_omitted_sub_0
def target_23_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"l", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Alien Registration Card", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Card", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:citizen", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:emigrant", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:foreigner", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:National Data Form", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:National Database Organization", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:National Identity Card", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Overseas Identity Card", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Pakistan Origin Card", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Registration Officer", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Registration Organization", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:things", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "26A", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩]
def target_23_sections_1 : List Section :=
  [⟨"body", "41A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def target_23_sections : List Section :=
  target_23_sections_0 ++ (target_23_sections_1)
def target_23 : TargetDoc := ⟨"ORD-VIII-2000", target_23_sections⟩
def refs_23_0 : List CrossRef := [⟨"ACT-XXXIII-2017", "body:25", "ORD-VIII-2000", "28", "", 28, 3⟩]
def refs_23 : List CrossRef := refs_23_0
def target_23_missing_sec_expected_0 : List (String × String × String) := []
theorem target_23_missing_sec_0 : crossMissingSectionFaults target_23 refs_23_0 = target_23_missing_sec_expected_0 := by decide +kernel
theorem target_23_missing_sec : crossMissingSectionFaults target_23 refs_23 = target_23_missing_sec_expected_0 := target_23_missing_sec_0
def target_23_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_23_omitted_sec_0 : crossOmittedSectionFaults target_23 refs_23_0 = target_23_omitted_sec_expected_0 := by decide +kernel
theorem target_23_omitted_sec : crossOmittedSectionFaults target_23 refs_23 = target_23_omitted_sec_expected_0 := target_23_omitted_sec_0
def target_23_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_23_missing_sub_0 : crossMissingSubFaults target_23 refs_23_0 = target_23_missing_sub_expected_0 := by decide +kernel
theorem target_23_missing_sub : crossMissingSubFaults target_23 refs_23 = target_23_missing_sub_expected_0 := target_23_missing_sub_0
def target_23_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_23_omitted_sub_0 : crossOmittedSubFaults target_23 refs_23_0 = target_23_omitted_sub_expected_0 := by decide +kernel
theorem target_23_omitted_sub : crossOmittedSubFaults target_23 refs_23 = target_23_omitted_sub_expected_0 := target_23_omitted_sub_0
def target_24_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:aerial line", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:area of supply", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:consumer", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:daily fine", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:distributing main", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:electric supply line", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:energy", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:main", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:public lamp", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:service line", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/m", .inForce⟩, ⟨"def:street", .inForce⟩, ⟨"1/ii/n", .inForce⟩, ⟨"def:works", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19A", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "26A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29A", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩]
def target_24_sections_1 : List Section :=
  [⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "39A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "50A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "54A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54B", .inForce, []⟩,
   ⟨"body", "54C", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/e/iv", .inForce⟩, ⟨"1/e/v", .inForce⟩, ⟨"1/e/vi", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/d/iv", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"sch1", "26", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def target_24_sections : List Section :=
  target_24_sections_0 ++ (target_24_sections_1)
def target_24 : TargetDoc := ⟨"ACT-IX-1910", target_24_sections⟩
def refs_24_0 : List CrossRef := [⟨"ORD-XXVIII-1965", "body:9", "ACT-IX-1910", "53", "", 58, 6⟩, ⟨"ACT-LVII-1952", "body:2", "ACT-IX-1910", "2", "h", 1, 14⟩, ⟨"ACT-LVII-1952", "body:11", "ACT-IX-1910", "53", "", 58, 6⟩, ⟨"ACT-XL-1997", "body:38", "ACT-IX-1910", "36", "", 38, 2⟩, ⟨"ACT-XXIV-1937", "body:2", "ACT-IX-1910", "37", "", 40, 16⟩]
def refs_24 : List CrossRef := refs_24_0
def target_24_missing_sec_expected_0 : List (String × String × String) := []
theorem target_24_missing_sec_0 : crossMissingSectionFaults target_24 refs_24_0 = target_24_missing_sec_expected_0 := by decide +kernel
theorem target_24_missing_sec : crossMissingSectionFaults target_24 refs_24 = target_24_missing_sec_expected_0 := target_24_missing_sec_0
def target_24_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_24_omitted_sec_0 : crossOmittedSectionFaults target_24 refs_24_0 = target_24_omitted_sec_expected_0 := by decide +kernel
theorem target_24_omitted_sec : crossOmittedSectionFaults target_24 refs_24 = target_24_omitted_sec_expected_0 := target_24_omitted_sec_0
def target_24_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_24_missing_sub_0 : crossMissingSubFaults target_24 refs_24_0 = target_24_missing_sub_expected_0 := by decide +kernel
theorem target_24_missing_sub : crossMissingSubFaults target_24 refs_24 = target_24_missing_sub_expected_0 := target_24_missing_sub_0
def target_24_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_24_omitted_sub_0 : crossOmittedSubFaults target_24 refs_24_0 = target_24_omitted_sub_expected_0 := by decide +kernel
theorem target_24_omitted_sub : crossOmittedSubFaults target_24 refs_24 = target_24_omitted_sub_expected_0 := target_24_omitted_sub_0
def target_25_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:ad hoc appointment", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:civil servant", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:initial appointment", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:pay", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:permanent post", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:selection authority", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:temporary post", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "12A", .omitted, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "15A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23A", .inForce, []⟩,
   ⟨"body", "23B", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩]
def target_25 : TargetDoc := ⟨"ACT-LXXI-1973", target_25_sections⟩
def refs_25_0 : List CrossRef := [⟨"PK-UNDATED-ESTACODE", "ch2:2.4", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch2:2.13", "ACT-LXXI-1973", "25", "", 31, 2⟩, ⟨"PK-UNDATED-ESTACODE", "ch2:3.1", "ACT-LXXI-1973", "6", "", 5, 6⟩, ⟨"PK-UNDATED-ESTACODE", "ch2:3.1", "ACT-LXXI-1973", "8", "", 7, 5⟩, ⟨"PK-UNDATED-ESTACODE", "ch2:3.1", "ACT-LXXI-1973", "6", "2/a", 5, 6⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:2.1", "ACT-LXXI-1973", "25", "", 31, 2⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:2.3", "ACT-LXXI-1973", "6", "2", 5, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:4.4", "ACT-LXXI-1973", "2", "1/c", 1, 8⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:8.2", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:8.3", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:8.3", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:9.11", "ACT-LXXI-1973", "15", "", 18, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:9.11", "ACT-LXXI-1973", "16", "", 20, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch4:1.2", "ACT-LXXI-1973", "25", "", 31, 2⟩, ⟨"PK-UNDATED-ESTACODE", "ch4:1.2", "ACT-LXXI-1973", "6", "2", 5, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch4:1.4", "ACT-LXXI-1973", "25", "", 31, 2⟩, ⟨"PK-UNDATED-ESTACODE", "ch4:2.1", "ACT-LXXI-1973", "6", "", 5, 6⟩, ⟨"PK-UNDATED-ESTACODE", "ch4:2.2", "ACT-LXXI-1973", "6", "", 5, 6⟩, ⟨"PK-UNDATED-ESTACODE", "ch4:2.3", "ACT-LXXI-1973", "6", "", 5, 6⟩, ⟨"PK-UNDATED-ESTACODE", "ch4:4.1", "ACT-LXXI-1973", "15", "", 18, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch4:4.1", "ACT-LXXI-1973", "16", "", 20, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch4:5.1", "ACT-LXXI-1973", "17", "", 21, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch4:5.3", "ACT-LXXI-1973", "17", "", 21, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch5:1", "ACT-LXXI-1973", "25", "", 31, 2⟩, ⟨"PK-UNDATED-ESTACODE", "ch5:4.1", "ACT-LXXI-1973", "14", "", 17, 3⟩, ⟨"PK-UNDATED-ESTACODE", "ch5:4.1", "ACT-LXXI-1973", "13", "1/i", 16, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch6:1.10", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch6:2.1", "ACT-LXXI-1973", "25", "1", 31, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch6:8.4", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch6:12.3", "ACT-LXXI-1973", "1", "2", 0, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch6:12.5", "ACT-LXXI-1973", "5", "", 4, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:1.1", "ACT-LXXI-1973", "8", "1", 7, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:1.1", "ACT-LXXI-1973", "8", "", 7, 5⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:1.2", "ACT-LXXI-1973", "8", "4", 7, 3⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:1.2", "ACT-LXXI-1973", "8", "4", 7, 3⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:1.2", "ACT-LXXI-1973", "8", "4", 7, 3⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:1.3", "ACT-LXXI-1973", "25", "", 31, 2⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:1.6", "ACT-LXXI-1973", "11", "2", 11, 5⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:1.6", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:1.6", "ACT-LXXI-1973", "11A", "", 12, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:2.3", "ACT-LXXI-1973", "25", "1", 31, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:6.3", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:6.3", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:6.3", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:6.3", "ACT-LXXI-1973", "5", "", 4, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:6.3", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch7:6.3", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch8:25.2", "ACT-LXXI-1973", "11", "3", 11, 6⟩, ⟨"PK-UNDATED-ESTACODE", "ch8:35.1", "ACT-LXXI-1973", "13", "1/i", 16, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch8:35.2", "ACT-LXXI-1973", "13", "1/i", 16, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch8:35.2", "ACT-LXXI-1973", "13", "1/i", 16, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch9:1.1", "ACT-LXXI-1973", "13", "", 16, 5⟩, ⟨"PK-UNDATED-ESTACODE", "ch9:5.4", "ACT-LXXI-1973", "14", "", 17, 3⟩, ⟨"PK-UNDATED-ESTACODE", "ch9:5.4", "ACT-LXXI-1973", "13", "1/i", 16, 1⟩, ⟨"PK-UNDATED-ESTACODE", "ch9:8.2", "ACT-LXXI-1973", "11", "3", 11, 6⟩, ⟨"PK-UNDATED-ESTACODE", "ch9:10.4", "ACT-LXXI-1973", "11", "3", 11, 6⟩, ⟨"PK-UNDATED-ESTACODE", "ch10:1.1", "ACT-LXXI-1973", "25", "", 31, 2⟩, ⟨"PK-UNDATED-ESTACODE", "ch10:6.3", "ACT-LXXI-1973", "10", "", 9, 1⟩, ⟨"ACT-XLII-1997", "body:2", "ACT-LXXI-1973", "2", "", 1, 23⟩]
def refs_25 : List CrossRef := refs_25_0
def target_25_missing_sec_expected_0 : List (String × String × String) := []
theorem target_25_missing_sec_0 : crossMissingSectionFaults target_25 refs_25_0 = target_25_missing_sec_expected_0 := by decide +kernel
theorem target_25_missing_sec : crossMissingSectionFaults target_25 refs_25 = target_25_missing_sec_expected_0 := target_25_missing_sec_0
def target_25_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_25_omitted_sec_0 : crossOmittedSectionFaults target_25 refs_25_0 = target_25_omitted_sec_expected_0 := by decide +kernel
theorem target_25_omitted_sec : crossOmittedSectionFaults target_25 refs_25 = target_25_omitted_sec_expected_0 := target_25_omitted_sec_0
def target_25_missing_sub_expected_0 : List (String × String × String × String) := [("PK-UNDATED-ESTACODE", "ch2:3.1", "6", "2/a")]
theorem target_25_missing_sub_0 : crossMissingSubFaults target_25 refs_25_0 = target_25_missing_sub_expected_0 := by decide +kernel
theorem target_25_missing_sub : crossMissingSubFaults target_25 refs_25 = target_25_missing_sub_expected_0 := target_25_missing_sub_0
def target_25_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_25_omitted_sub_0 : crossOmittedSubFaults target_25 refs_25_0 = target_25_omitted_sub_expected_0 := by decide +kernel
theorem target_25_omitted_sub : crossOmittedSubFaults target_25 refs_25 = target_25_omitted_sub_expected_0 := target_25_omitted_sub_0
def target_26_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/b/i", .inForce⟩, ⟨"1A/b/ii", .inForce⟩, ⟨"1A/b/iii", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ia", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .omitted, []⟩]
def target_26 : TargetDoc := ⟨"ORD-XLV-1977", target_26_sections⟩
def refs_26_0 : List CrossRef := [⟨"PK-UNDATED-ESTACODE", "ch3:6.1", "ORD-XLV-1977", "7A", "", 9, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:6.1", "ORD-XLV-1977", "10", "", 12, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:6.5", "ORD-XLV-1977", "7A", "", 9, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:6.5", "ORD-XLV-1977", "7A", "", 9, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:6.5", "ORD-XLV-1977", "7A", "", 9, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:7.3", "ORD-XLV-1977", "10", "", 12, 0⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:7.4", "ORD-XLV-1977", "7", "", 8, 21⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:7.4", "ORD-XLV-1977", "7", "b", 8, 21⟩, ⟨"PK-UNDATED-ESTACODE", "ch3:7.5", "ORD-XLV-1977", "7", "b", 8, 21⟩]
def refs_26 : List CrossRef := refs_26_0
def target_26_missing_sec_expected_0 : List (String × String × String) := []
theorem target_26_missing_sec_0 : crossMissingSectionFaults target_26 refs_26_0 = target_26_missing_sec_expected_0 := by decide +kernel
theorem target_26_missing_sec : crossMissingSectionFaults target_26 refs_26 = target_26_missing_sec_expected_0 := target_26_missing_sec_0
def target_26_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_26_omitted_sec_0 : crossOmittedSectionFaults target_26 refs_26_0 = target_26_omitted_sec_expected_0 := by decide +kernel
theorem target_26_omitted_sec : crossOmittedSectionFaults target_26 refs_26 = target_26_omitted_sec_expected_0 := target_26_omitted_sec_0
def target_26_missing_sub_expected_0 : List (String × String × String × String) := [("PK-UNDATED-ESTACODE", "ch3:7.4", "7", "b"), ("PK-UNDATED-ESTACODE", "ch3:7.5", "7", "b")]
theorem target_26_missing_sub_0 : crossMissingSubFaults target_26 refs_26_0 = target_26_missing_sub_expected_0 := by decide +kernel
theorem target_26_missing_sub : crossMissingSubFaults target_26 refs_26 = target_26_missing_sub_expected_0 := target_26_missing_sub_0
def target_26_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_26_omitted_sub_0 : crossOmittedSubFaults target_26 refs_26_0 = target_26_omitted_sub_expected_0 := by decide +kernel
theorem target_26_omitted_sub : crossOmittedSubFaults target_26 refs_26 = target_26_omitted_sub_expected_0 := target_26_omitted_sub_0
def target_27_sections_0 : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/g/xi", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"def:accused", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:assest", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:associates", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Benamidar", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Chairman National Accountability Bureau", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Conciliation Committee", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Judge", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Deputy Chairman National Accountability Bureau", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:National Accountability Bureau", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Freezing", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Holder of public office", .inForce⟩, ⟨"n/i", .inForce⟩, ⟨"n/ii", .inForce⟩, ⟨"n/iii", .inForce⟩, ⟨"n/iv", .inForce⟩, ⟨"n/v", .inForce⟩, ⟨"n/vi", .inForce⟩, ⟨"def:Vice-Chairman", .inForce⟩, ⟨"n/vii", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Offence", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Private Person", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Property", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Public at Large", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Government Property", .inForce⟩, ⟨"u", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"ba/i", .inForce⟩, ⟨"ba/ii", .inForce⟩, ⟨"ba/iii", .inForce⟩, ⟨"c", .omitted⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"aa/i", .inForce⟩, ⟨"aa/ii", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a/vi", .inForce⟩, ⟨"a/vii", .omitted⟩, ⟨"a/viii", .inForce⟩, ⟨"a/ix", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a/x", .inForce⟩, ⟨"a/xi", .inForce⟩, ⟨"a/xii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .omitted⟩]⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "14", .omitted, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "16B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .omitted⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"c", .omitted⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .omitted⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .omitted, []⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def target_27_sections_1 : List Section :=
  [⟨"body", "25A", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "31A", .omitted, []⟩,
   ⟨"body", "31B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "31C", .inForce, []⟩,
   ⟨"body", "31D", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "31DD", .inForce, []⟩,
   ⟨"body", "31E", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .omitted⟩]⟩,
   ⟨"body", "32A", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "33A", .inForce, []⟩,
   ⟨"body", "33B", .inForce, []⟩,
   ⟨"body", "33C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "33D", .inForce, []⟩,
   ⟨"body", "33E", .inForce, []⟩,
   ⟨"body", "33F", .inForce, []⟩,
   ⟨"body", "33G", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "34A", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, [⟨"2", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩]
def target_27_sections : List Section :=
  target_27_sections_0 ++ (target_27_sections_1)
def target_27 : TargetDoc := ⟨"ORD-XVIII-1999", target_27_sections⟩
def refs_27_0 : List CrossRef := [⟨"PK-UNDATED-ESTACODE", "ch7:3", "ORD-XVIII-1999", "31A", "", 36, 0⟩]
def refs_27 : List CrossRef := refs_27_0
def target_27_missing_sec_expected_0 : List (String × String × String) := []
theorem target_27_missing_sec_0 : crossMissingSectionFaults target_27 refs_27_0 = target_27_missing_sec_expected_0 := by decide +kernel
theorem target_27_missing_sec : crossMissingSectionFaults target_27 refs_27 = target_27_missing_sec_expected_0 := target_27_missing_sec_0
def target_27_omitted_sec_expected_0 : List (String × String × String) := [("PK-UNDATED-ESTACODE", "ch7:3", "31A")]
theorem target_27_omitted_sec_0 : crossOmittedSectionFaults target_27 refs_27_0 = target_27_omitted_sec_expected_0 := by decide +kernel
theorem target_27_omitted_sec : crossOmittedSectionFaults target_27 refs_27 = target_27_omitted_sec_expected_0 := target_27_omitted_sec_0
def target_27_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_27_missing_sub_0 : crossMissingSubFaults target_27 refs_27_0 = target_27_missing_sub_expected_0 := by decide +kernel
theorem target_27_missing_sub : crossMissingSubFaults target_27 refs_27 = target_27_missing_sub_expected_0 := target_27_missing_sub_0
def target_27_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_27_omitted_sub_0 : crossOmittedSubFaults target_27 refs_27_0 = target_27_omitted_sub_expected_0 := by decide +kernel
theorem target_27_omitted_sub : crossOmittedSubFaults target_27 refs_27 = target_27_omitted_sub_expected_0 := target_27_omitted_sub_0
def target_28_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:directing staff", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:School", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/ea", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "16A", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/ca", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩]
def target_28 : TargetDoc := ⟨"ORD-XCIX-2002", target_28_sections⟩
def refs_28_0 : List CrossRef := [⟨"PK-UNDATED-ESTACODE", "ch7:10", "ORD-XCIX-2002", "16A", "", 16, 0⟩]
def refs_28 : List CrossRef := refs_28_0
def target_28_missing_sec_expected_0 : List (String × String × String) := []
theorem target_28_missing_sec_0 : crossMissingSectionFaults target_28 refs_28_0 = target_28_missing_sec_expected_0 := by decide +kernel
theorem target_28_missing_sec : crossMissingSectionFaults target_28 refs_28 = target_28_missing_sec_expected_0 := target_28_missing_sec_0
def target_28_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_28_omitted_sec_0 : crossOmittedSectionFaults target_28 refs_28_0 = target_28_omitted_sec_expected_0 := by decide +kernel
theorem target_28_omitted_sec : crossOmittedSectionFaults target_28 refs_28 = target_28_omitted_sec_expected_0 := target_28_omitted_sec_0
def target_28_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_28_missing_sub_0 : crossMissingSubFaults target_28 refs_28_0 = target_28_missing_sub_expected_0 := by decide +kernel
theorem target_28_missing_sub : crossMissingSubFaults target_28 refs_28 = target_28_missing_sub_expected_0 := target_28_missing_sub_0
def target_28_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_28_omitted_sub_0 : crossOmittedSubFaults target_28 refs_28_0 = target_28_omitted_sub_expected_0 := by decide +kernel
theorem target_28_omitted_sub : crossOmittedSubFaults target_28 refs_28 = target_28_omitted_sub_expected_0 := target_28_omitted_sub_0
def target_29_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:document", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"def:intelligence agency", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:model", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:Munitions of war", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:photograph", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:prohibited place", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/f", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:sketch", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:Superintendent of Police", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:unauthorized access", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .omitted⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12A", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩]
def target_29 : TargetDoc := ⟨"ACT-XIX-1923", target_29_sections⟩
def refs_29_0 : List CrossRef := [⟨"PK-UNDATED-ESTACODE", "ch8:9.2", "ACT-XIX-1923", "5", "", 5, 8⟩]
def refs_29 : List CrossRef := refs_29_0
def target_29_missing_sec_expected_0 : List (String × String × String) := []
theorem target_29_missing_sec_0 : crossMissingSectionFaults target_29 refs_29_0 = target_29_missing_sec_expected_0 := by decide +kernel
theorem target_29_missing_sec : crossMissingSectionFaults target_29 refs_29 = target_29_missing_sec_expected_0 := target_29_missing_sec_0
def target_29_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_29_omitted_sec_0 : crossOmittedSectionFaults target_29 refs_29_0 = target_29_omitted_sec_expected_0 := by decide +kernel
theorem target_29_omitted_sec : crossOmittedSectionFaults target_29 refs_29 = target_29_omitted_sec_expected_0 := target_29_omitted_sec_0
def target_29_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_29_missing_sub_0 : crossMissingSubFaults target_29 refs_29_0 = target_29_missing_sub_expected_0 := by decide +kernel
theorem target_29_missing_sub : crossMissingSubFaults target_29 refs_29 = target_29_missing_sub_expected_0 := target_29_missing_sub_0
def target_29_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_29_omitted_sub_0 : crossOmittedSubFaults target_29 refs_29_0 = target_29_omitted_sub_expected_0 := by decide +kernel
theorem target_29_omitted_sub : crossOmittedSubFaults target_29 refs_29 = target_29_omitted_sub_expected_0 := target_29_omitted_sub_0
def target_30_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:civil servant", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Tribunal", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"3/c/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩]
def target_30 : TargetDoc := ⟨"ACT-LXX-1973", target_30_sections⟩
def refs_30_0 : List CrossRef := [⟨"PK-UNDATED-ESTACODE", "ch10:5.1", "ACT-LXX-1973", "8", "", 10, 5⟩]
def refs_30 : List CrossRef := refs_30_0
def target_30_missing_sec_expected_0 : List (String × String × String) := []
theorem target_30_missing_sec_0 : crossMissingSectionFaults target_30 refs_30_0 = target_30_missing_sec_expected_0 := by decide +kernel
theorem target_30_missing_sec : crossMissingSectionFaults target_30 refs_30 = target_30_missing_sec_expected_0 := target_30_missing_sec_0
def target_30_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_30_omitted_sec_0 : crossOmittedSectionFaults target_30 refs_30_0 = target_30_omitted_sec_expected_0 := by decide +kernel
theorem target_30_omitted_sec : crossOmittedSectionFaults target_30 refs_30 = target_30_omitted_sec_expected_0 := target_30_omitted_sec_0
def target_30_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_30_missing_sub_0 : crossMissingSubFaults target_30 refs_30_0 = target_30_missing_sub_expected_0 := by decide +kernel
theorem target_30_missing_sub : crossMissingSubFaults target_30 refs_30 = target_30_missing_sub_expected_0 := target_30_missing_sub_0
def target_30_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_30_omitted_sub_0 : crossOmittedSubFaults target_30 refs_30_0 = target_30_omitted_sub_expected_0 := by decide +kernel
theorem target_30_omitted_sub : crossOmittedSubFaults target_30 refs_30 = target_30_omitted_sub_expected_0 := target_30_omitted_sub_0
def target_31_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩,
   ⟨"body", "4", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩]
def target_31 : TargetDoc := ⟨"ACT-V-1882", target_31_sections⟩
def refs_31_0 : List CrossRef := [⟨"ORD-LIV-1965", "body:4", "ACT-V-1882", "62", "", 61, 9⟩]
def refs_31 : List CrossRef := refs_31_0
def target_31_missing_sec_expected_0 : List (String × String × String) := []
theorem target_31_missing_sec_0 : crossMissingSectionFaults target_31 refs_31_0 = target_31_missing_sec_expected_0 := by decide +kernel
theorem target_31_missing_sec : crossMissingSectionFaults target_31 refs_31 = target_31_missing_sec_expected_0 := target_31_missing_sec_0
def target_31_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_31_omitted_sec_0 : crossOmittedSectionFaults target_31 refs_31_0 = target_31_omitted_sec_expected_0 := by decide +kernel
theorem target_31_omitted_sec : crossOmittedSectionFaults target_31 refs_31 = target_31_omitted_sec_expected_0 := target_31_omitted_sec_0
def target_31_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_31_missing_sub_0 : crossMissingSubFaults target_31 refs_31_0 = target_31_missing_sub_expected_0 := by decide +kernel
theorem target_31_missing_sub : crossMissingSubFaults target_31 refs_31 = target_31_missing_sub_expected_0 := target_31_missing_sub_0
def target_31_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_31_omitted_sub_0 : crossOmittedSubFaults target_31 refs_31_0 = target_31_omitted_sub_expected_0 := by decide +kernel
theorem target_31_omitted_sub : crossOmittedSubFaults target_31 refs_31 = target_31_omitted_sub_expected_0 := target_31_omitted_sub_0
def target_32_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:account", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:account-holder", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:central depository", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:central depository register", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:central depository system", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:debenture", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:document evidencing title", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:eligible pledgee", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:information", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:issuer", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:jumbo certificates", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:participant", .inForce⟩, ⟨"17/a", .inForce⟩, ⟨"17/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"17/b/i", .inForce⟩, ⟨"17/b/ii", .inForce⟩, ⟨"17/b/iii", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"19/a", .inForce⟩, ⟨"19/b", .inForce⟩, ⟨"19/c", .inForce⟩, ⟨"19/d", .inForce⟩, ⟨"19/d/i", .inForce⟩, ⟨"19/d/ii", .inForce⟩, ⟨"19/d/iii", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:register of members", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:register of debenture-holders", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:security", .inForce⟩, ⟨"24/a", .inForce⟩, ⟨"24/b", .inForce⟩, ⟨"24/c", .inForce⟩, ⟨"24/d", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:State Bank", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:stock exchange", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:sub-account", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:sub-account holder", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩]
def target_32_sections_1 : List Section :=
  [⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩]
def target_32_sections : List Section :=
  target_32_sections_0 ++ (target_32_sections_1)
def target_32 : TargetDoc := ⟨"ACT-XIX-1997", target_32_sections⟩
def refs_32_0 : List CrossRef := [⟨"ACT-XXXI-2016", "body:2", "ACT-XIX-1997", "2", "5", 1, 7⟩, ⟨"ACT-III-2015", "body:46", "ACT-XIX-1997", "2", "3", 1, 3⟩, ⟨"ACT-III-2015", "body:46", "ACT-XIX-1997", "2", "17", 1, 33⟩, ⟨"ACT-III-2015", "body:46", "ACT-XIX-1997", "2", "28", 1, 72⟩]
def refs_32 : List CrossRef := refs_32_0
def target_32_missing_sec_expected_0 : List (String × String × String) := []
theorem target_32_missing_sec_0 : crossMissingSectionFaults target_32 refs_32_0 = target_32_missing_sec_expected_0 := by decide +kernel
theorem target_32_missing_sec : crossMissingSectionFaults target_32 refs_32 = target_32_missing_sec_expected_0 := target_32_missing_sec_0
def target_32_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_32_omitted_sec_0 : crossOmittedSectionFaults target_32 refs_32_0 = target_32_omitted_sec_expected_0 := by decide +kernel
theorem target_32_omitted_sec : crossOmittedSectionFaults target_32 refs_32 = target_32_omitted_sec_expected_0 := target_32_omitted_sec_0
def target_32_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_32_missing_sub_0 : crossMissingSubFaults target_32 refs_32_0 = target_32_missing_sub_expected_0 := by decide +kernel
theorem target_32_missing_sub : crossMissingSubFaults target_32 refs_32 = target_32_missing_sub_expected_0 := target_32_missing_sub_0
def target_32_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_32_omitted_sub_0 : crossOmittedSubFaults target_32 refs_32_0 = target_32_omitted_sub_expected_0 := by decide +kernel
theorem target_32_omitted_sub : crossOmittedSubFaults target_32 refs_32 = target_32_omitted_sub_expected_0 := target_32_omitted_sub_0
def target_33_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:ambulance", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:axle weight", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:certificate of registration", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:contract carriage", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:delivery van", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:driver", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:emergency vehicle", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:fares", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:goods vehicle", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:heavy transport vehicle", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:intersection", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:invalid carriage", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:licensing authority", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:light transport vehicle", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:locomotive", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:motor cab", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:motor car", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:motor cycle", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:motor vehicle", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"24/a", .inForce⟩, ⟨"24/b", .inForce⟩, ⟨"24/c", .inForce⟩, ⟨"24/c/i", .inForce⟩, ⟨"24/c/ii", .inForce⟩, ⟨"24/c/iii", .inForce⟩, ⟨"24/c/iv", .inForce⟩, ⟨"24/c/v", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:permit", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:private carrier", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:public carrier", .inForce⟩, ⟨"29", .inForce⟩, ⟨"def:public highway", .inForce⟩, ⟨"30", .inForce⟩, ⟨"def:public place", .inForce⟩, ⟨"31", .inForce⟩, ⟨"def:public service vehicle", .inForce⟩, ⟨"32", .inForce⟩, ⟨"def:registered axle weight", .inForce⟩, ⟨"33", .inForce⟩, ⟨"def:registered laden weight", .inForce⟩, ⟨"34", .inForce⟩, ⟨"def:registering authority", .inForce⟩, ⟨"35", .inForce⟩, ⟨"def:school bus", .inForce⟩, ⟨"36", .inForce⟩, ⟨"def:semi-trailer", .inForce⟩, ⟨"37", .inForce⟩, ⟨"def:stage carriage", .inForce⟩, ⟨"38", .inForce⟩, ⟨"39", .inForce⟩, ⟨"def:tractor", .inForce⟩, ⟨"40", .inForce⟩, ⟨"def:traffic signs", .inForce⟩, ⟨"41", .inForce⟩, ⟨"def:trailer", .inForce⟩, ⟨"42", .inForce⟩, ⟨"def:transport vehicle", .inForce⟩, ⟨"43", .inForce⟩, ⟨"def:unladen weight", .inForce⟩, ⟨"44", .inForce⟩, ⟨"def:weight", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def target_33_sections_1 : List Section :=
  [⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32A", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/ee", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/ii/a", .inForce⟩, ⟨"6/ii/b", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"6/iv", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47A", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/c/vi", .inForce⟩, ⟨"1/c/vii", .inForce⟩, ⟨"1/c/viii", .inForce⟩, ⟨"1/c/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩, ⟨"6", .omitted⟩, ⟨"7", .inForce⟩]⟩]
def target_33_sections_2 : List Section :=
  [⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "65", .omitted, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "67A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "67C", .inForce, []⟩,
   ⟨"body", "67D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "67E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67F", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67G", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"2/xxxii", .inForce⟩, ⟨"2/xxxiii", .inForce⟩, ⟨"2/xxxiv", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/iii", .inForce⟩, ⟨"7/iv", .inForce⟩, ⟨"7A", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "89A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"prov", .inForce⟩]⟩]
def target_33_sections_3 : List Section :=
  [⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "101A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"2", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "111A", .inForce, []⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "112AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "116A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "sectionI", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"sch2", "sectionI/a", .inForce, []⟩,
   ⟨"sch2", "sectionI/b", .inForce, []⟩,
   ⟨"sch2", "sectionI/c", .inForce, []⟩,
   ⟨"sch2", "sectionI/d", .inForce, []⟩,
   ⟨"sch2", "sectionI/e", .inForce, []⟩,
   ⟨"sch2", "sectionI/f", .inForce, []⟩,
   ⟨"sch2", "sectionI/g", .inForce, []⟩,
   ⟨"sch2", "sectionI/h", .inForce, []⟩,
   ⟨"sch2", "sectionI/i", .inForce, []⟩,
   ⟨"sch2", "sectionI/j", .inForce, []⟩,
   ⟨"sch2", "sectionI/k", .inForce, []⟩,
   ⟨"sch2", "sectionII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/3", .inForce, []⟩,
   ⟨"sch2", "sectionII/4", .inForce, []⟩,
   ⟨"sch2", "sectionII/4A", .inForce, []⟩,
   ⟨"sch2", "sectionII/5", .inForce, []⟩,
   ⟨"sch2", "sectionII/6", .inForce, []⟩,
   ⟨"sch2", "sectionII/7", .inForce, []⟩,
   ⟨"sch2", "sectionIII", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"sch2", "sectionIII/a", .inForce, []⟩,
   ⟨"sch2", "sectionIII/b", .inForce, []⟩,
   ⟨"sch2", "sectionIII/c", .inForce, []⟩,
   ⟨"sch2", "sectionIII/d", .inForce, []⟩,
   ⟨"sch2", "sectionIII/e", .inForce, []⟩,
   ⟨"sch2", "sectionIII/f", .inForce, []⟩,
   ⟨"sch2", "sectionIII/g", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, []⟩,
   ⟨"sch3", "7", .inForce, []⟩,
   ⟨"sch3", "8", .inForce, []⟩,
   ⟨"sch7", "1", .inForce, []⟩,
   ⟨"sch7", "2", .inForce, []⟩,
   ⟨"sch7", "3", .inForce, []⟩,
   ⟨"sch7", "4", .inForce, []⟩,
   ⟨"sch7", "5", .inForce, []⟩,
   ⟨"sch7", "6", .inForce, []⟩,
   ⟨"sch7", "7", .inForce, []⟩,
   ⟨"sch7", "8", .inForce, []⟩,
   ⟨"sch7", "9", .inForce, []⟩,
   ⟨"sch7", "10", .inForce, []⟩,
   ⟨"sch7", "11", .inForce, []⟩,
   ⟨"sch7", "12", .inForce, []⟩,
   ⟨"sch7", "13", .inForce, []⟩,
   ⟨"sch7", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch7", "15", .inForce, []⟩,
   ⟨"sch7", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch7", "17", .inForce, []⟩,
   ⟨"sch7", "18", .inForce, []⟩,
   ⟨"sch7", "19", .inForce, []⟩,
   ⟨"sch7", "20", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch8", "1", .inForce, []⟩,
   ⟨"sch8", "2", .inForce, []⟩,
   ⟨"sch8", "3", .inForce, []⟩,
   ⟨"sch8", "4", .inForce, []⟩,
   ⟨"sch8", "5", .inForce, []⟩,
   ⟨"sch8", "6", .inForce, []⟩,
   ⟨"sch8", "7", .inForce, []⟩,
   ⟨"sch8", "8", .inForce, []⟩,
   ⟨"sch8", "9", .inForce, []⟩,
   ⟨"sch8", "10", .inForce, []⟩,
   ⟨"sch8", "11", .inForce, []⟩,
   ⟨"sch8", "12", .inForce, []⟩,
   ⟨"sch8", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch8", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch8", "15", .inForce, []⟩,
   ⟨"sch8", "16", .inForce, []⟩,
   ⟨"sch8", "17", .inForce, []⟩,
   ⟨"sch8", "18", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch3", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/6", .inForce, []⟩,
   ⟨"sch3", "partI/7", .inForce, []⟩,
   ⟨"sch3", "partI/8", .inForce, []⟩,
   ⟨"sch3", "partI/9", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩]
def target_33_sections_4 : List Section :=
  [⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/6", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/6", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/1", .inForce, []⟩,
   ⟨"sch3", "partI/2", .inForce, []⟩,
   ⟨"sch3", "partI/3", .inForce, []⟩,
   ⟨"sch3", "partI/4", .inForce, []⟩,
   ⟨"sch3", "partI/5", .inForce, []⟩,
   ⟨"sch3", "partI/6", .inForce, []⟩,
   ⟨"sch3", "partI/7", .inForce, []⟩,
   ⟨"sch3", "partI/8", .inForce, []⟩,
   ⟨"sch3", "partI/9", .inForce, []⟩,
   ⟨"sch3", "partI/10", .inForce, []⟩,
   ⟨"sch3", "partI/11", .inForce, []⟩,
   ⟨"sch3", "partI/12", .inForce, []⟩,
   ⟨"sch3", "partI/13", .inForce, []⟩,
   ⟨"sch3", "partII", .inForce, []⟩,
   ⟨"sch3", "partIII", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch3", "partIII/a", .inForce, []⟩,
   ⟨"sch3", "partIII/b", .inForce, []⟩,
   ⟨"sch3", "partIII/c", .inForce, []⟩,
   ⟨"sch3", "partIII/d", .inForce, []⟩,
   ⟨"sch3", "partIII/e", .inForce, []⟩,
   ⟨"sch4", "partA", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch4", "partA/2", .inForce, []⟩,
   ⟨"sch4", "partA/3", .inForce, []⟩,
   ⟨"sch4", "partA/4", .inForce, []⟩,
   ⟨"sch4", "partB", .inForce, []⟩,
   ⟨"sch4", "partC", .inForce, []⟩,
   ⟨"sch5", "partA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"sch5", "partA/1", .inForce, []⟩,
   ⟨"sch5", "partA/2", .inForce, []⟩,
   ⟨"sch5", "partA/3", .inForce, []⟩,
   ⟨"sch5", "partA/4", .inForce, []⟩,
   ⟨"sch5", "partA/5", .inForce, []⟩,
   ⟨"sch5", "partA/6", .inForce, []⟩,
   ⟨"sch5", "partA/7", .inForce, []⟩,
   ⟨"sch5", "partA/8", .inForce, []⟩,
   ⟨"sch5", "partA/9", .inForce, []⟩,
   ⟨"sch5", "partB", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/g", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"sch5", "partB/1", .inForce, []⟩,
   ⟨"sch5", "partB/2", .inForce, []⟩,
   ⟨"sch5", "partB/3", .inForce, []⟩,
   ⟨"sch5", "partB/4", .inForce, []⟩,
   ⟨"sch5", "partB/5", .inForce, []⟩,
   ⟨"sch5", "partB/6", .inForce, []⟩,
   ⟨"sch5", "partB/7", .inForce, []⟩,
   ⟨"sch5", "partB/8", .inForce, []⟩,
   ⟨"sch5", "partB/9", .inForce, []⟩,
   ⟨"sch5", "partB/10", .inForce, [⟨"g", .inForce⟩]⟩,
   ⟨"sch5", "partB/11", .inForce, []⟩,
   ⟨"sch5", "partB/12", .inForce, []⟩,
   ⟨"sch5", "partB/13", .inForce, []⟩,
   ⟨"sch5", "partB/14", .inForce, []⟩,
   ⟨"sch8", "1", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch8", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch8", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch8", "4", .inForce, []⟩,
   ⟨"sch9", "partI", .inForce, [⟨"131", .inForce⟩]⟩,
   ⟨"sch9", "partI/131", .inForce, []⟩,
   ⟨"sch10", "1", .inForce, []⟩,
   ⟨"sch10", "2", .inForce, []⟩,
   ⟨"sch10", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch10", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch10", "5", .inForce, []⟩,
   ⟨"sch10", "6", .inForce, []⟩,
   ⟨"sch10", "7", .inForce, []⟩,
   ⟨"sch10", "8", .inForce, []⟩,
   ⟨"sch10", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"sch11", "1", .inForce, []⟩,
   ⟨"sch11", "2", .inForce, []⟩,
   ⟨"sch11", "3", .inForce, []⟩,
   ⟨"sch11", "4", .inForce, []⟩,
   ⟨"sch11", "5", .inForce, []⟩,
   ⟨"sch12", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩, ⟨"37", .inForce⟩, ⟨"38", .inForce⟩, ⟨"39", .inForce⟩, ⟨"40", .inForce⟩, ⟨"41", .inForce⟩, ⟨"42", .inForce⟩, ⟨"43", .inForce⟩, ⟨"44", .inForce⟩, ⟨"45", .inForce⟩, ⟨"46", .inForce⟩, ⟨"47", .inForce⟩, ⟨"48", .inForce⟩, ⟨"49", .inForce⟩, ⟨"50", .inForce⟩, ⟨"51", .inForce⟩, ⟨"52", .inForce⟩, ⟨"53", .inForce⟩, ⟨"54", .inForce⟩, ⟨"55", .inForce⟩, ⟨"56", .inForce⟩, ⟨"57", .inForce⟩, ⟨"58", .inForce⟩, ⟨"59", .inForce⟩, ⟨"60", .inForce⟩, ⟨"61", .inForce⟩, ⟨"62", .inForce⟩, ⟨"63", .inForce⟩, ⟨"64", .inForce⟩, ⟨"65", .inForce⟩, ⟨"66", .inForce⟩, ⟨"67", .inForce⟩, ⟨"68", .inForce⟩, ⟨"69", .inForce⟩, ⟨"70", .inForce⟩, ⟨"71", .inForce⟩]⟩,
   ⟨"sch12", "partI/1", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch12", "partI/1", .inForce, []⟩,
   ⟨"sch12", "partI/2", .inForce, []⟩,
   ⟨"sch12", "partI/3", .inForce, []⟩]
def target_33_sections_5 : List Section :=
  [⟨"sch12", "partI/4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch12", "partI/5", .inForce, []⟩,
   ⟨"sch12", "partI/6", .inForce, []⟩,
   ⟨"sch12", "partI/7", .inForce, []⟩,
   ⟨"sch12", "partI/8", .inForce, []⟩,
   ⟨"sch12", "partI/9", .inForce, []⟩,
   ⟨"sch12", "partI/10", .inForce, []⟩,
   ⟨"sch12", "partI/11", .inForce, []⟩,
   ⟨"sch12", "partI/12", .inForce, []⟩,
   ⟨"sch12", "partI/13", .inForce, []⟩,
   ⟨"sch12", "partI/15", .inForce, []⟩,
   ⟨"sch12", "partI/16", .inForce, []⟩,
   ⟨"sch12", "partI/17", .inForce, []⟩,
   ⟨"sch12", "partI/18", .inForce, []⟩,
   ⟨"sch12", "partI/19", .inForce, []⟩,
   ⟨"sch12", "partI/20", .inForce, []⟩,
   ⟨"sch12", "partI/21", .inForce, []⟩,
   ⟨"sch12", "partI/22", .inForce, []⟩,
   ⟨"sch12", "partI/23", .inForce, []⟩,
   ⟨"sch12", "partI/24", .inForce, []⟩,
   ⟨"sch12", "partI/25", .inForce, []⟩,
   ⟨"sch12", "partI/26", .inForce, []⟩,
   ⟨"sch12", "partI/27", .inForce, []⟩,
   ⟨"sch12", "partI/28", .inForce, []⟩,
   ⟨"sch12", "partI/29", .inForce, []⟩,
   ⟨"sch12", "partI/30", .inForce, []⟩,
   ⟨"sch12", "partI/31", .inForce, []⟩,
   ⟨"sch12", "partI/32", .inForce, []⟩,
   ⟨"sch12", "partI/33", .inForce, []⟩,
   ⟨"sch12", "partI/34", .inForce, []⟩,
   ⟨"sch12", "partI/35", .inForce, []⟩,
   ⟨"sch12", "partI/36", .inForce, []⟩,
   ⟨"sch12", "partI/37", .inForce, []⟩,
   ⟨"sch12", "partI/38", .inForce, []⟩,
   ⟨"sch12", "partI/39", .inForce, []⟩,
   ⟨"sch12", "partI/40", .inForce, []⟩,
   ⟨"sch12", "partI/41", .inForce, []⟩,
   ⟨"sch12", "partI/42", .inForce, []⟩,
   ⟨"sch12", "partI/43", .inForce, []⟩,
   ⟨"sch12", "partI/44", .inForce, []⟩,
   ⟨"sch12", "partI/45", .inForce, []⟩,
   ⟨"sch12", "partI/46", .inForce, []⟩,
   ⟨"sch12", "partI/47", .inForce, []⟩,
   ⟨"sch12", "partI/48", .inForce, []⟩,
   ⟨"sch12", "partI/49", .inForce, []⟩,
   ⟨"sch12", "partI/50", .inForce, []⟩,
   ⟨"sch12", "partI/51", .inForce, []⟩,
   ⟨"sch12", "partI/52", .inForce, []⟩,
   ⟨"sch12", "partI/53", .inForce, []⟩,
   ⟨"sch12", "partI/54", .inForce, []⟩,
   ⟨"sch12", "partI/55", .inForce, []⟩,
   ⟨"sch12", "partI/56", .inForce, []⟩,
   ⟨"sch12", "partI/57", .inForce, []⟩,
   ⟨"sch12", "partI/58", .inForce, []⟩,
   ⟨"sch12", "partI/59", .inForce, []⟩,
   ⟨"sch12", "partI/60", .inForce, []⟩,
   ⟨"sch12", "partI/61", .inForce, []⟩,
   ⟨"sch12", "partI/62", .inForce, []⟩,
   ⟨"sch12", "partI/63", .inForce, []⟩,
   ⟨"sch12", "partI/64", .inForce, []⟩,
   ⟨"sch12", "partI/65", .inForce, []⟩,
   ⟨"sch12", "partI/66", .inForce, []⟩,
   ⟨"sch12", "partI/67", .inForce, []⟩,
   ⟨"sch12", "partI/68", .inForce, []⟩,
   ⟨"sch12", "partI/69", .inForce, []⟩,
   ⟨"sch12", "partI/70", .inForce, []⟩,
   ⟨"sch12", "partI/71", .inForce, []⟩,
   ⟨"sch14", "1", .inForce, []⟩,
   ⟨"sch14", "125", .inForce, []⟩,
   ⟨"sch14", "2", .inForce, []⟩,
   ⟨"sch14", "3", .inForce, []⟩,
   ⟨"sch14", "4", .inForce, []⟩,
   ⟨"sch14", "5", .inForce, []⟩,
   ⟨"sch14", "6", .inForce, []⟩,
   ⟨"sch14", "7", .inForce, []⟩,
   ⟨"sch14", "8", .inForce, []⟩]
def target_33_sections : List Section :=
  target_33_sections_0 ++ (target_33_sections_1 ++ (target_33_sections_2 ++ (target_33_sections_3 ++ (target_33_sections_4 ++ (target_33_sections_5)))))
def target_33 : TargetDoc := ⟨"ORD-XIX-1965", target_33_sections⟩
def refs_33_0 : List CrossRef := [⟨"ACT-XXXI-2016", "body:2", "ORD-XIX-1965", "2", "23", 1, 44⟩, ⟨"ACT-IV-1939", "body:125", "ORD-XIX-1965", "122", "", 136, 2⟩, ⟨"ACT-IV-1939", "body:125", "ORD-XIX-1965", "14", "", 14, 3⟩]
def refs_33 : List CrossRef := refs_33_0
def target_33_missing_sec_expected_0 : List (String × String × String) := []
theorem target_33_missing_sec_0 : crossMissingSectionFaults target_33 refs_33_0 = target_33_missing_sec_expected_0 := by decide +kernel
theorem target_33_missing_sec : crossMissingSectionFaults target_33 refs_33 = target_33_missing_sec_expected_0 := target_33_missing_sec_0
def target_33_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_33_omitted_sec_0 : crossOmittedSectionFaults target_33 refs_33_0 = target_33_omitted_sec_expected_0 := by decide +kernel
theorem target_33_omitted_sec : crossOmittedSectionFaults target_33 refs_33 = target_33_omitted_sec_expected_0 := target_33_omitted_sec_0
def target_33_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_33_missing_sub_0 : crossMissingSubFaults target_33 refs_33_0 = target_33_missing_sub_expected_0 := by decide +kernel
theorem target_33_missing_sub : crossMissingSubFaults target_33 refs_33 = target_33_missing_sub_expected_0 := target_33_missing_sub_0
def target_33_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_33_omitted_sub_0 : crossOmittedSubFaults target_33 refs_33_0 = target_33_omitted_sub_expected_0 := by decide +kernel
theorem target_33_omitted_sub : crossOmittedSubFaults target_33 refs_33 = target_33_omitted_sub_expected_0 := target_33_omitted_sub_0
end PkLaw.Gen.Cross6
