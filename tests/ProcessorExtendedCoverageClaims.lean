-- SPDX-License-Identifier: Apache-2.0
-- Keep an accepted complete body and a concrete decoder gap distinct.
import ProcessorCoverage
open ProcessorCoverage
attribute [local irreducible] scan

example : scan Arguments_code.length Arguments_code = (93, 32, .complete) :=
  @checked_Arguments_code
example : scan Clone_slotsCode.length Clone_slotsCode = (175, 43, .decode) :=
  @checked_Clone_slotsCode
example : scan Unary_code.length Unary_code = (278, 87, .complete) :=
  @checked_Unary_code
example : scan EnterCode_pushCode.length EnterCode_pushCode = (825, 145, .complete) :=
  @checked_EnterCode_pushCode
example : scan Clone_code.length Clone_code = (518, 126, .complete) :=
  @checked_Clone_code
example : scan IndirectCode_runsCode.length IndirectCode_runsCode = (363, 102, .complete) :=
  @checked_IndirectCode_runsCode
example : scan Division_code32.length Division_code32 = (232, 80, .complete) :=
  @checked_Division_code32
example : scan Compare_code.length Compare_code = (486, 112, .complete) :=
  @checked_Compare_code
